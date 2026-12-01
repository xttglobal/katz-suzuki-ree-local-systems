/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiCoefficientSiteCoherence
import Ladic.CoefficientUnitAdjunctionComposition

/-! The specified coefficient pullback comparisons satisfy associativity
for any four commutative triangles. -/
noncomputable section
namespace Suzuki.PointCoherence
open CategoryTheory CategoryTheory.Functor AlgebraicGeometry Ladic Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000
set_option maxRecDepth 2500
variable (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
variable {W X Y Z : Scheme.{0}}

def pushComp (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k) :=
  largeCoefficientPushforwardCompIso E f g ≪≫ eqToIso (congrArg (largeCoefficientPushforward E) h)

def pullComp (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k) :=
  largeCoefficientPullbackCompIso E f g ≪≫ eqToIso (congrArg (largeCoefficientPullback E) h)

private theorem pushComp_section (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k)
    (M : SheafOfModules.{1} (largeCoefficientRing X E)) (U : Z.ProEt)
    (x : M.val.obj (op (siteObj f (siteObj g U)))) :
    (((pushComp E f g k h).hom.app M).val.app (op U)) x =
      M.val.presheaf.map (siteComp f g k h U).op x := by
  subst k
  rfl

theorem pushComp_assoc (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (fg : W ⟶ Y) (gh : X ⟶ Z) (fgh : W ⟶ Z)
    (a : f ≫ g = fg) (b : g ≫ h = gh) (c : f ≫ gh = fgh) (d : fg ≫ h = fgh) :
    isoWhiskerLeft (largeCoefficientPushforward E f) (pushComp E g h gh b) ≪≫ pushComp E f gh fgh c =
      (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (pushComp E f g fg a) _ ≪≫ pushComp E fg h fgh d := by
  ext M U x
  change (((pushComp E f gh fgh c).hom.app M).val.app U)
      ((((pushComp E g h gh b).hom.app ((largeCoefficientPushforward E f).obj M)).val.app U) x) =
    (((pushComp E fg h fgh d).hom.app M).val.app U)
      ((((pushComp E f g fg a).hom.app M).val.app (op (siteObj h U.unop))) x)
  rw [pushComp_section, pushComp_section, pushComp_section, pushComp_section]
  change M.val.presheaf.map _ (M.val.presheaf.map _ x) = M.val.presheaf.map _ (M.val.presheaf.map _ x)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  exact congrArg (fun t => M.val.presheaf.map t.op x) (siteComp_assoc f g h fg gh fgh a b c d U.unop).symm

private theorem adjointComparison {C D : Type*} [Category* C] [Category* D]
    {F F' : C ⥤ D} {G G' : D ⥤ C} (A : F ⊣ G) (B : F' ⊣ G') (e : G ≅ G') :
    Adjunction.leftAdjointUniq (A.ofNatIsoRight e) B =
      (conjugateIsoEquiv B A).symm e.symm := by
  ext M
  apply ((A.ofNatIsoRight e).homEquiv _ _).injective
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_unit]
  change B.unit.app M = (A.unit.app M ≫ G.map (((conjugateEquiv B A).symm e.inv).app M)) ≫ e.hom.app _
  rw [← unit_conjugateEquiv_symm B A e.inv M, Category.assoc, Iso.inv_hom_id_app]
  exact (Category.comp_id (B.unit.app M)).symm

private theorem pullComp_adjoint (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k) :
    pullComp E f g k h = Adjunction.leftAdjointCompIso (largeCoefficientPullbackAdjunction E g)
      (largeCoefficientPullbackAdjunction E f) (largeCoefficientPullbackAdjunction E k)
      (pushComp E f g k h) := by
  subst k
  simp only [pullComp, pushComp, eqToIso_refl, Iso.trans_refl]
  exact adjointComparison _ _ _

theorem pullComp_assoc (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (fg : W ⟶ Y) (gh : X ⟶ Z) (fgh : W ⟶ Z)
    (a : f ≫ g = fg) (b : g ≫ h = gh) (c : f ≫ gh = fgh) (d : fg ≫ h = fgh) :
    isoWhiskerLeft (largeCoefficientPullback E h) (pullComp E f g fg a) ≪≫ pullComp E fg h fgh d =
      (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight (pullComp E g h gh b) _ ≪≫ pullComp E f gh fgh c := by
  simp only [pullComp_adjoint]
  apply Adjunction.leftAdjointCompIso_assoc
  exact pushComp_assoc E f g h fg gh fgh a b c d

end Suzuki.PointCoherence
