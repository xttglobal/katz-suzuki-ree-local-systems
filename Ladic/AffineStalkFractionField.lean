/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineOpenFractionField

/-! Local rings of an integral affine scheme inject into its specified
fraction field; the maps agree with open-section germs. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R : CommRingCat.{u}) [IsDomain R]
  (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]

def affineStalkToFractionField (x : Spec R) : (Spec R).presheaf.stalk x →+* F :=
  (affineFunctionFieldEquiv R F).toRingHom.comp
    (algebraMap ((Spec R).presheaf.stalk x) (Spec R).functionField)

theorem affineStalkToFractionField_injective (x : Spec R) :
    Function.Injective (affineStalkToFractionField R F x) :=
  (affineFunctionFieldEquiv R F).injective.comp
    (IsFractionRing.injective ((Spec R).presheaf.stalk x) (Spec R).functionField)

theorem affineStalkToFractionField_germ (x : Spec R)
    (U : (Spec R).Opens) [Nonempty U] (hx : x ∈ U) (r : Γ(Spec R, U)) :
    affineStalkToFractionField R F x ((Spec R).presheaf.germ U x hx r) =
      affineOpenToFractionField R F U r := by
  exact congrArg (affineFunctionFieldEquiv R F)
    (Scheme.algebraMap_germ_eq_germToFunctionField (X := Spec R) hx r)

end Ladic
