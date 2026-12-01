/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleAbInverseImageCoherence
public import Ladic.ProetaleGmCohomologyPullback

/-! Coherence of the structural Gm coefficient map, proved from the
geometric fiber-product projections and adjunctions. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local irreducible] Adjunction.leftAdjointUniq

 theorem proetaleGmBaseChange_id (X : Scheme.{u}) :
    proetaleGmBaseChange (𝟙 X) =
      (proetaleAbPushforwardIdIso X).inv.app (largeProetaleMultiplicativeGroup X) := by
  ext U a
  rfl

theorem proetaleGmInverseImageMap_id (X : Scheme.{u}) :
    (proetaleAbInverseImageIdIso X).hom.app (largeProetaleMultiplicativeGroup X) =
      proetaleGmInverseImageMap (𝟙 X) := by
  let M := largeProetaleMultiplicativeGroup X
  have h : (proetaleAbInverseImageAdjunction (𝟙 X)).homEquiv M M
      (proetaleGmInverseImageMap (𝟙 X)) ≫ (proetaleAbPushforwardIdIso X).hom.app M = 𝟙 M :=
    (congrArg (fun a => a ≫ (proetaleAbPushforwardIdIso X).hom.app M)
      ((proetaleGmInverseImageMap_transpose (𝟙 X)).trans (proetaleGmBaseChange_id X))).trans
      ((proetaleAbPushforwardIdIso X).app M).inv_hom_id
  have hc := leftAdjointComparison_hom_comp
    (proetaleAbInverseImageAdjunction (𝟙 X)) Adjunction.id
    (proetaleAbPushforwardIdIso X) (proetaleGmInverseImageMap (𝟙 X)) (𝟙 M) h
  exact (Category.comp_id ((proetaleAbInverseImageIdIso X).hom.app M)).symm.trans hc

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The coefficient map for the composite is pullback through the
successive projections and the associativity isomorphism. -/
theorem proetaleGmBaseChange_comp :
    proetaleGmBaseChange g ≫
      ((proetaleBaseChange g).sheafPushforwardContinuous Ab.{u+1}
        (ProEt.topology Z) (ProEt.topology Y)).map (proetaleGmBaseChange f) ≫
      (proetaleAbPushforwardCompIso f g).hom.app (largeProetaleMultiplicativeGroup X) =
    proetaleGmBaseChange (f ≫ g) := by
  ext U a
  apply ULift.ext
  change Units.map _ (Units.map _ (Units.map _ a.down.toMul)) = Units.map _ a.down.toMul
  apply Units.ext
  exact congrArg (fun h : ((proetaleBaseChange (f ≫ g)).obj U.unop).left ⟶ U.unop.left =>
    h.appTop.hom a.down.toMul.val) (proetaleBaseChangeCompIso_fst_fst f g U.unop)

/-- The inverse-image comparison preserves the structural Gm coefficient
morphisms. -/
theorem proetaleGmInverseImageMap_comp :
    (proetaleAbInverseImageCompIso f g).hom.app (largeProetaleMultiplicativeGroup Z) ≫
      proetaleGmInverseImageMap (f ≫ g) =
    (proetaleAbInverseImage f).map (proetaleGmInverseImageMap g) ≫ proetaleGmInverseImageMap f := by
  let a := (proetaleAbInverseImageAdjunction g).comp (proetaleAbInverseImageAdjunction f)
  let δ := proetaleAbPushforwardCompIso f g
  have ht : a.homEquiv _ _
      ((proetaleAbInverseImage f).map (proetaleGmInverseImageMap g) ≫ proetaleGmInverseImageMap f) =
      proetaleGmBaseChange g ≫
        ((proetaleBaseChange g).sheafPushforwardContinuous Ab.{u+1}
          (ProEt.topology Z) (ProEt.topology Y)).map (proetaleGmBaseChange f) := by
    simpa only [proetaleGmInverseImageMap_transpose] using
      compositeAdjunction_transpose (proetaleAbInverseImageAdjunction g)
        (proetaleAbInverseImageAdjunction f)
        (proetaleGmInverseImageMap g) (proetaleGmInverseImageMap f)
  apply leftAdjointComparison_hom_comp a (proetaleAbInverseImageAdjunction (f ≫ g)) δ
  exact (congrArg (fun k => k ≫ δ.hom.app (largeProetaleMultiplicativeGroup X)) ht).trans
    ((Category.assoc (proetaleGmBaseChange g)
      (((proetaleBaseChange g).sheafPushforwardContinuous Ab.{u+1}
        (ProEt.topology Z) (ProEt.topology Y)).map (proetaleGmBaseChange f))
      (δ.hom.app (largeProetaleMultiplicativeGroup X))).trans
      ((proetaleGmBaseChange_comp f g).trans
        (proetaleGmInverseImageMap_transpose (f ≫ g)).symm))

end Ladic
