/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoveringModuleNativeUnitDeckCovariance

/-! Geometric coefficient-unit forward maps respect composition and
commutative squares over the base. This supplies covariance under
constructed original cover isomorphisms, without defining any action by
transport. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry
universe u
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem coefficientUnitCompositePointMap_comp
    {W X Y Z : Scheme.{u}} (d : X ⟶ Y) (e : W ⟶ X)
    (q : Y ⟶ Z) (r : X ⟶ Z) (t : W ⟶ Z)
    (hd : d ≫ q = r) (he : e ≫ r = t) (V : Z.ProEt) :
    coefficientUnitCompositePointMap e r t he V ≫
      coefficientUnitCompositePointMap d q r hd V =
      coefficientUnitCompositePointMap (e ≫ d) q t
        (by rw [Category.assoc, hd, he]) V := by
  unfold coefficientUnitCompositePointMap
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst]
  · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]

theorem coefficientUnitCompositeForward_comp
    {W X Y Z : Scheme.{u}} (d : X ⟶ Y) (e : W ⟶ X)
    (q : Y ⟶ Z) (r : X ⟶ Z) (t : W ⟶ Z)
    (hd : d ≫ q = r) (he : e ≫ r = t) :
    coefficientUnitCompositeForward L d q r hd ≫
      coefficientUnitCompositeForward L e r t he =
      coefficientUnitCompositeForward L (e ≫ d) q t
        (by rw [Category.assoc, hd, he]) := by
  ext V s
  apply ContinuousMap.ext
  intro x
  have hL := coefficientUnitCompositeForward_sections L e r t he V.unop
    (((coefficientUnitCompositeForward L d q r hd).val.app V) s) x
  have hR := coefficientUnitCompositeForward_sections L d q r hd V.unop s
    (coefficientUnitCompositePointMap e r t he V.unop x)
  have hC := coefficientUnitCompositeForward_sections L (e ≫ d) q t
    (by rw [Category.assoc, hd, he]) V.unop s x
  let s' : C((pullback V.unop.hom q : Scheme.{u}), ULift.{u+1} L) := s
  have hp := coefficientUnitCompositePointMap_comp d e q r t hd he V.unop
  have hv := congrArg
    (fun f : (pullback V.unop.hom t : Scheme.{u}) ⟶
        (pullback V.unop.hom q : Scheme.{u}) => s' (f x)) hp
  exact hL.trans (hR.trans (hv.trans hC.symm))

theorem coefficientUnitCompositeForward_id
    {X Z : Scheme.{u}} (q : X ⟶ Z) :
    coefficientUnitCompositeForward L (𝟙 X) q q (Category.id_comp q) = 𝟙 _ := by
  ext V s
  apply ContinuousMap.ext
  intro x
  have h := coefficientUnitCompositeForward_sections L (𝟙 X) q q
    (Category.id_comp q) V.unop s x
  have hp : coefficientUnitCompositePointMap (𝟙 X) q q (Category.id_comp q) V.unop =
      𝟙 (pullback V.unop.hom q : Scheme.{u}) := by
    unfold coefficientUnitCompositePointMap
    apply pullback.hom_ext
    · simp only [pullback.lift_fst, Category.id_comp]
    · simp only [pullback.lift_snd, Category.comp_id, Category.id_comp]
  let s' : C((pullback V.unop.hom q : Scheme.{u}), ULift.{u+1} L) := s
  exact h.trans (congrArg
    (fun f : (pullback V.unop.hom q : Scheme.{u}) ⟶
        (pullback V.unop.hom q : Scheme.{u}) => s' (f x)) hp)

private theorem coefficientUnitCompositeForward_eq
    {X Y Z : Scheme.{u}} (d e : X ⟶ Y) (q : Y ⟶ Z) (r : X ⟶ Z)
    (hd : d ≫ q = r) (he : e ≫ q = r) (h : d = e) :
    coefficientUnitCompositeForward L d q r hd =
      coefficientUnitCompositeForward L e q r he := by
  cases h
  rfl

theorem coefficientUnitCompositeForward_square
    {X Y Z : Scheme.{u}} (e : X ⟶ Y) (q : Y ⟶ Z) (r : X ⟶ Z)
    (he : e ≫ q = r) (a : Y ⟶ Y) (b : X ⟶ X)
    (ha : a ≫ q = q) (hb : b ≫ r = r) (h : e ≫ a = b ≫ e) :
    coefficientUnitCompositeForward L a q q ha ≫
        coefficientUnitCompositeForward L e q r he =
      coefficientUnitCompositeForward L e q r he ≫
        coefficientUnitCompositeForward L b r r hb := by
  rw [coefficientUnitCompositeForward_comp, coefficientUnitCompositeForward_comp]
  exact coefficientUnitCompositeForward_eq L _ _ _ _ _ _ h

end Ladic
