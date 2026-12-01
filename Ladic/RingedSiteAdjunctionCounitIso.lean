/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! Ringed-site pushforward adjunction counit is invertible when the
underlying site adjunction unit is invertible. All ring comparisons and
their triangle compatibilities remain the data. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory
universe u v u' v' w z
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {F : C ⥤ D} {G : D ⥤ C}
  {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}}
  [Functor.IsContinuous F J K] [Functor.IsContinuous G K J]
  (adj : F ⊣ G)
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{w} J K).obj R)
  (ψ : R ⟶ (G.sheafPushforwardContinuous RingCat.{w} K J).obj S)
  (H₁ : Functor.whiskerRight (NatTrans.op adj.counit) R.obj =
    ψ.hom ≫ G.op.whiskerLeft φ.hom)
  (H₂ : φ.hom ≫ F.op.whiskerLeft ψ.hom ≫
    Functor.whiskerRight (NatTrans.op adj.unit) S.obj = 𝟙 S.obj)

theorem ringedSiteAdjunction_counit_isIso [IsIso adj.unit]
    (M : SheafOfModules.{z} S) :
    IsIso ((SheafOfModules.pushforwardPushforwardAdj adj φ ψ H₁ H₂).counit.app M) := by
  let q := (SheafOfModules.pushforwardPushforwardAdj adj φ ψ H₁ H₂).counit.app M
  let E := SheafOfModules.forget S ⋙ PresheafOfModules.toPresheaf S.obj
  haveI : ∀ U, IsIso ((E.map q).app U) := by
    intro U
    have hmap : IsIso (M.val.presheaf.map (adj.unit.app U.unop).op) := inferInstance
    have he : (E.map q).app U = M.val.presheaf.map (adj.unit.app U.unop).op := by
      ext t
      exact SheafOfModules.pushforwardPushforwardAdj_counit_app_val_app
        adj φ ψ H₁ H₂ M U t
    rw [he]
    exact hmap
  haveI : IsIso (E.map q) := NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso q E

end Ladic
