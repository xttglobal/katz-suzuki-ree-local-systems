/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleAbInverseImageCoherence
public import Ladic.EllAdicCoefficientPullback

/-! Coherence of the lifted ell-adic coefficient map, proved from
precomposition of continuous functions along geometric projections. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local irreducible] Adjunction.leftAdjointUniq

variable (p : ℕ) [Fact p.Prime]

theorem ellAdicBaseChange_id (X : Scheme.{u}) :
    ellAdicBaseChange (𝟙 X) p =
      (proetaleAbPushforwardIdIso X).inv.app (((sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u+1}).obj (X.ellAdicSheaf p))) := by
  ext U a
  rfl

theorem ellAdicInverseImageMap_id (X : Scheme.{u}) :
    (proetaleAbInverseImageIdIso X).hom.app (((sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u+1}).obj (X.ellAdicSheaf p))) =
      ellAdicInverseImageMap (𝟙 X) p := by
  let M := ((sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u+1}).obj (X.ellAdicSheaf p))
  have h : (proetaleAbInverseImageAdjunction (𝟙 X)).homEquiv M M
      (ellAdicInverseImageMap (𝟙 X) p) ≫ (proetaleAbPushforwardIdIso X).hom.app M = 𝟙 M :=
    (congrArg (fun a => a ≫ (proetaleAbPushforwardIdIso X).hom.app M)
      ((ellAdicInverseImageMap_transpose (𝟙 X) p).trans (ellAdicBaseChange_id p X))).trans
      ((proetaleAbPushforwardIdIso X).app M).inv_hom_id
  have hc := leftAdjointComparison_hom_comp
    (proetaleAbInverseImageAdjunction (𝟙 X)) Adjunction.id
    (proetaleAbPushforwardIdIso X) (ellAdicInverseImageMap (𝟙 X) p) (𝟙 M) h
  exact (Category.comp_id ((proetaleAbInverseImageIdIso X).hom.app M)).symm.trans hc

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The coefficient map for the composite is pullback through the
successive projections and the associativity isomorphism. -/
theorem ellAdicBaseChange_comp :
    ellAdicBaseChange g p ≫
      ((proetaleBaseChange g).sheafPushforwardContinuous Ab.{u+1}
        (ProEt.topology Z) (ProEt.topology Y)).map (ellAdicBaseChange f p) ≫
      (proetaleAbPushforwardCompIso f g).hom.app (((sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u+1}).obj (X.ellAdicSheaf p))) =
    ellAdicBaseChange (f ≫ g) p := by
  ext U a
  change ULift.{u+1} C(U.unop.left, ℤ_[p]) at a
  apply ULift.ext
  apply ContinuousMap.ext
  intro z
  exact congrArg (fun h : ((proetaleBaseChange (f ≫ g)).obj U.unop).left ⟶ U.unop.left =>
    a.down (h.base.hom z)) (proetaleBaseChangeCompIso_fst_fst f g U.unop)

/-- The inverse-image comparison preserves the structural ell-adic
coefficient morphisms. -/
theorem ellAdicInverseImageMap_comp :
    (proetaleAbInverseImageCompIso f g).hom.app (((sheafCompose (ProEt.topology Z) AddCommGrpCat.uliftFunctor.{u+1}).obj (Z.ellAdicSheaf p))) ≫
      ellAdicInverseImageMap (f ≫ g) p =
    (proetaleAbInverseImage f).map (ellAdicInverseImageMap g p) ≫ ellAdicInverseImageMap f p := by
  let a := (proetaleAbInverseImageAdjunction g).comp (proetaleAbInverseImageAdjunction f)
  let δ := proetaleAbPushforwardCompIso f g
  have ht : a.homEquiv _ _
      ((proetaleAbInverseImage f).map (ellAdicInverseImageMap g p) ≫ ellAdicInverseImageMap f p) =
      ellAdicBaseChange g p ≫
        ((proetaleBaseChange g).sheafPushforwardContinuous Ab.{u+1}
          (ProEt.topology Z) (ProEt.topology Y)).map (ellAdicBaseChange f p) := by
    simpa only [ellAdicInverseImageMap_transpose] using
      compositeAdjunction_transpose (proetaleAbInverseImageAdjunction g)
        (proetaleAbInverseImageAdjunction f)
        (ellAdicInverseImageMap g p) (ellAdicInverseImageMap f p)
  apply leftAdjointComparison_hom_comp a (proetaleAbInverseImageAdjunction (f ≫ g)) δ
  exact (congrArg (fun k => k ≫ δ.hom.app (((sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u+1}).obj (X.ellAdicSheaf p)))) ht).trans
    ((Category.assoc (ellAdicBaseChange g p)
      (((proetaleBaseChange g).sheafPushforwardContinuous Ab.{u+1}
        (ProEt.topology Z) (ProEt.topology Y)).map (ellAdicBaseChange f p))
      (δ.hom.app (((sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u+1}).obj (X.ellAdicSheaf p))))).trans
      ((ellAdicBaseChange_comp p f g).trans
        (ellAdicInverseImageMap_transpose (f ≫ g) p).symm))

end Ladic
