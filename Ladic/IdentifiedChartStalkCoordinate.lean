/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.IdentifiedChartStalkFractionField

/-! A coordinate is an element of the original chart-point stalk, and
its function-field value follows from the generic diagram. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
set_option autoImplicit false

def identifiedChartStalkCoordinate {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (g : Spec R ⟶ Y) [IsOpenImmersion g] (x : Spec R) (r : R) : Y.presheaf.stalk (g x) :=
  (asIso (g.stalkMap x)).commRingCatIsoToRingEquiv.symm (StructureSheaf.toStalk R x r)

theorem identifiedChartStalkCoordinate_fractionField
    {R : CommRingCat.{u}} [IsDomain R] {F : Type u} [Field F]
    [Algebra R F] [IsFractionRing R F] {Y : Scheme.{u}} [IsIntegral Y]
    (g : Spec R ⟶ Y) [IsOpenImmersion g] (d : Y.functionField ≃+* F) (τ : F ≃+* F)
    (h : Spec.map (CommRingCat.ofHom (τ.toRingHom.comp (algebraMap R F))) ≫ g =
      Spec.map (CommRingCat.ofHom d.toRingHom) ≫ Y.fromSpecStalk (genericPoint Y))
    (x : Spec R) (r : R) :
    d (algebraMap (Y.presheaf.stalk (g x)) Y.functionField
      (identifiedChartStalkCoordinate g x r)) = τ (algebraMap R F r) := by
  let z := identifiedChartStalkCoordinate g x r
  have hg : g.stalkMap x z = StructureSheaf.toStalk R x r :=
    (asIso (g.stalkMap x)).commRingCatIsoToRingEquiv.apply_symm_apply _
  have hz := identifiedChart_stalkFractionField g d τ h x z
  refine hz.trans (congrArg τ ?_)
  rw [hg]
  change affineFunctionFieldEquiv R F
    (algebraMap ((Spec R).presheaf.stalk x) (Spec R).functionField
      (StructureSheaf.toStalk R x r)) = algebraMap R F r
  rw [specStalk_to_functionField]
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (RingEquiv.refl R) r

end Ladic
