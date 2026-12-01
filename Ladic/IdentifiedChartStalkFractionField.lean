/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineStalkFractionField
public import Ladic.DedekindModelGeneric
public import Ladic.SchemeStalkFunctionField
public import Ladic.SchemeGenericAutomorphism

/-! An identified generic chart square determines the embedding of all
chart local rings into the identified global function field. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R : CommRingCat.{u}} [IsDomain R] {F : Type u} [Field F]
  [Algebra R F] [IsFractionRing R F] {Y : Scheme.{u}} [IsIntegral Y]
  (g : Spec R ⟶ Y) [IsOpenImmersion g]
  (d : Y.functionField ≃+* F) (τ : F ≃+* F)
  (h : Spec.map (CommRingCat.ofHom (τ.toRingHom.comp (algebraMap R F))) ≫ g =
    Spec.map (CommRingCat.ofHom d.toRingHom) ≫ Y.fromSpecStalk (genericPoint Y))

include h

theorem identifiedChart_functionFieldMap :
    d.toRingHom = τ.toRingHom.comp ((affineFunctionFieldEquiv R F).toRingHom.comp
      (functionFieldMap g (genericPoint_eq_of_isOpenImmersion g))) := by
  let D := CommRingCat.ofHom (affineFunctionFieldEquiv R F).toRingHom
  let P := CommRingCat.ofHom (functionFieldMap g (genericPoint_eq_of_isOpenImmersion g))
  let T := CommRingCat.ofHom τ.toRingHom
  let E := CommRingCat.ofHom d.toRingHom
  let η := Y.fromSpecStalk (genericPoint Y)
  have hs : Spec.map E = Spec.map T ≫ Spec.map D ≫ Spec.map P := by
    apply (cancel_mono η).mp
    calc
      Spec.map E ≫ η = Spec.map
          (CommRingCat.ofHom (τ.toRingHom.comp (algebraMap R F))) ≫ g := h.symm
      _ = (Spec.map T ≫ Spec.map (CommRingCat.ofHom (algebraMap R F))) ≫ g := by
        rw [← Spec.map_comp]; rfl
      _ = (Spec.map T ≫ (fractionGenericIso R F).hom ≫
          (Spec R).fromSpecStalk (genericPoint (Spec R))) ≫ g := by
        simpa only [Category.assoc] using
          (congrArg (fun a => (Spec.map T ≫ a) ≫ g) (fractionGenericIso_chart R F)).symm
      _ = (Spec.map T ≫ Spec.map D) ≫
          ((Spec R).fromSpecStalk (genericPoint (Spec R)) ≫ g) := by
        simp only [Category.assoc]; rfl
      _ = (Spec.map T ≫ Spec.map D) ≫ (Spec.map P ≫ η) := by
        rw [functionFieldMap_fromSpecStalk g (genericPoint_eq_of_isOpenImmersion g)]
      _ = (Spec.map T ≫ Spec.map D ≫ Spec.map P) ≫ η := by simp only [Category.assoc]
  rw [← Spec.map_comp, ← Spec.map_comp] at hs
  exact congrArg CommRingCat.Hom.hom
    (congrArg Quiver.Hom.unop (Scheme.Spec.map_injective hs))

theorem identifiedChart_stalkFractionField (x : Spec R) (z : Y.presheaf.stalk (g x)) :
    d (algebraMap (Y.presheaf.stalk (g x)) Y.functionField z) =
      τ (affineStalkToFractionField R F x (g.stalkMap x z)) := by
  have hz := RingHom.congr_fun (identifiedChart_functionFieldMap g d τ h)
    (algebraMap (Y.presheaf.stalk (g x)) Y.functionField z)
  exact hz.trans (congrArg (fun a => τ (affineFunctionFieldEquiv R F a))
    (RingHom.congr_fun (functionFieldMap_stalk g
      (genericPoint_eq_of_isOpenImmersion g) x) z))

end Ladic
