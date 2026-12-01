/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleZariskiModuleSite
public import Ladic.ProetaleBaseChange

/-! The inverse image of a Zariski open is naturally the base change of its
pro-etale object. The comparison also identifies the maps on regular
functions, including the canonical open-section coordinates. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

def proetaleOpenBaseChangeObjIso (U : Y.Opens) :
    (opensToProetale X).obj (f ⁻¹ᵁ U) ≅
      (proetaleBaseChange f).obj ((opensToProetale Y).obj U) :=
  MorphismProperty.Over.isoMk (isPullback_morphismRestrict f U).isoPullback
    (isPullback_morphismRestrict f U).isoPullback_hom_snd

@[reassoc]
theorem proetaleOpenBaseChangeObjIso_hom_fst (U : Y.Opens) :
    (proetaleOpenBaseChangeObjIso f U).hom.left ≫ pullback.fst U.ι f = f ∣_ U :=
  (isPullback_morphismRestrict f U).isoPullback_hom_fst

@[reassoc]
theorem proetaleOpenBaseChangeObjIso_hom_snd (U : Y.Opens) :
    (proetaleOpenBaseChangeObjIso f U).hom.left ≫ pullback.snd U.ι f =
      (f ⁻¹ᵁ U).ι :=
  (isPullback_morphismRestrict f U).isoPullback_hom_snd

/-- This compares site functors, not just their object sets. -/
def proetaleOpenBaseChangeIso :
    Opens.map f.base ⋙ opensToProetale X ≅
      opensToProetale Y ⋙ proetaleBaseChange f :=
  NatIso.ofComponents (proetaleOpenBaseChangeObjIso f) (by
    intro U V i
    apply MorphismProperty.Over.Hom.ext
    apply (cancel_mono (pullback.snd (Scheme.Opens.ι (X := Y) V) f)).mp
    exact (MorphismProperty.Over.w
      (((Opens.map f.base ⋙ opensToProetale X).map i) ≫
        (proetaleOpenBaseChangeObjIso f V).hom)).trans
      (MorphismProperty.Over.w
        ((proetaleOpenBaseChangeObjIso f U).hom ≫
          ((opensToProetale Y ⋙ proetaleBaseChange f).map i))).symm)

/-- Regular functions pull back through the open-section isomorphisms. -/
theorem morphismRestrict_appTop_topIso_inv (U : Y.Opens) (r : Γ(Y, U)) :
    (f ∣_ U).appTop (U.topIso.inv r) =
      (f ⁻¹ᵁ U).topIso.inv (f.app U r) := by
  have h : (f ∣_ U).appTop =
      U.topIso.hom ≫ f.app U ≫ (f ⁻¹ᵁ U).topIso.inv := by
    have hr := congrArg
      (fun k : (f ⁻¹ᵁ U).toScheme ⟶ U.toScheme => k.appTop)
      (Scheme.Hom.resLE_eq_morphismRestrict f (U := U))
    have hs := Scheme.Hom.resLE_app_top f (U := U) (V := f ⁻¹ᵁ U) le_rfl
    have ha := congrArg
      (fun k : Γ(Y, U) ⟶ Γ(X, f ⁻¹ᵁ U) =>
        U.topIso.hom ≫ k ≫ (f ⁻¹ᵁ U).topIso.inv)
      (Scheme.Hom.appLE_eq_app f (U := U))
    exact hr.symm.trans (hs.trans ha)
  have hi : U.topIso.hom (U.topIso.inv r) = r :=
    ConcreteCategory.congr_hom U.topIso.inv_hom_id r
  exact (ConcreteCategory.congr_hom h (U.topIso.inv r)).trans
    (congrArg (fun z : Γ(Y, U) => (f ⁻¹ᵁ U).topIso.inv (f.app U z)) hi)

/-- The chosen categorical fiber product has the same scalar pullback. -/
theorem proetaleOpenBaseChangeObjIso_appTop (U : Y.Opens) (r : Γ(Y, U)) :
    (proetaleOpenBaseChangeObjIso f U).hom.left.appTop
        ((pullback.fst U.ι f).appTop (U.topIso.inv r)) =
      (f ⁻¹ᵁ U).topIso.inv (f.app U r) := by
  have h := congrArg (fun k : (f ⁻¹ᵁ U).toScheme ⟶ U.toScheme => k.appTop)
    (proetaleOpenBaseChangeObjIso_hom_fst f U)
  rw [Scheme.Hom.comp_appTop] at h
  have hv := ConcreteCategory.congr_hom h (U.topIso.inv r)
  exact hv.trans (morphismRestrict_appTop_topIso_inv f U r)

end Ladic
