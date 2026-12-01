/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGaussianGeometricComposition

/-! Transporting the exact-functor action on Ext commutes with
natural isomorphisms and iterated exact inverse images. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 550000
universe w
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [HasExt.{w} C] [HasExt.{w} D] [HasExt.{w} E]
variable {X Y : C} {X' Y' : D} {X'' Y'' : E}
def transportExt (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (b : F.obj X ≅ X') (d : F.obj Y ≅ Y') {i : ℕ} (x : Ext.{w} X Y i) : Ext.{w} X' Y' i :=
  ((Ext.mk₀ b.inv).comp (x.mapExactFunctor F) (zero_add i)).comp (Ext.mk₀ d.hom) (add_zero i)

variable (F G : C ⥤ D) [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    [PreservesFiniteColimits F] [PreservesFiniteColimits G]

theorem transportExt_iso [EnoughInjectives C] (a : F ≅ G) (b : F.obj X ≅ X') (d : F.obj Y ≅ Y')
    (b' : G.obj X ≅ X') (d' : G.obj Y ≅ Y')
    (hx : b.inv ≫ a.hom.app X = b'.inv) (hy : d.inv ≫ a.hom.app Y = d'.inv)
    {i : ℕ} (x : Ext.{w} X Y i) : transportExt F b d x = transportExt G b' d' x := by
  have post : d.hom = a.hom.app Y ≫ d'.hom := by
    apply (cancel_epi d.inv).mp
    rw [d.inv_hom_id,← Category.assoc,hy,d'.inv_hom_id]
  have nat := ext_mapExactFunctor_higher_naturality F G a.hom i x
  unfold transportExt
  rw [post,← Ext.mk₀_comp_mk₀,← Ext.comp_assoc_of_second_deg_zero,
    Ext.comp_assoc_of_third_deg_zero _ (x.mapExactFunctor F),nat,
    Ext.mk₀_comp_mk₀_assoc,hx]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
variable (M : D ⥤ E) [M.Additive] [PreservesFiniteLimits M] [PreservesFiniteColimits M]

theorem transportExt_comp [EnoughInjectives C] (b : F.obj X ≅ X') (d : F.obj Y ≅ Y') (b' : M.obj X' ≅ X'') (d' : M.obj Y' ≅ Y'')
    {i : ℕ} (x : Ext.{w} X Y i) :
    transportExt M b' d' (transportExt F b d x) =
    transportExt (F ⋙ M) ((M.mapIso b) ≪≫ b') ((M.mapIso d) ≪≫ d') x := by
  unfold transportExt
  simp only [Ext.mapExactFunctor_comp,Ext.mapExactFunctor_mk₀,ext_mapExactFunctor_compFunctor,
    Iso.trans_inv,Iso.trans_hom,Functor.mapIso_inv,Functor.mapIso_hom]
  simp only [Ext.comp_assoc_of_third_deg_zero,Ext.mk₀_comp_mk₀_assoc,Ext.mk₀_comp_mk₀]

end Katz.AnalyticSite
