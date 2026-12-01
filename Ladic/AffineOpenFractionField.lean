/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeFunctionFieldChart

/-! Regular sections on every nonempty open of an integral affine scheme
embed in a specified fraction field, naturally under restriction. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R : CommRingCat.{u}) [IsDomain R]
  (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]

def affineRingToOpen (U : (Spec R).Opens) : R →+* Γ(Spec R, U) :=
  algebraMap R Γ(Spec R, U)

def affineFunctionFieldEquiv : (Spec R).functionField ≃+* F :=
  IsFractionRing.ringEquivOfRingEquiv (K := (Spec R).functionField)
    (L := F) (RingEquiv.refl R)

def affineOpenToFractionField (U : (Spec R).Opens) [Nonempty U] : Γ(Spec R, U) →+* F :=
  (affineFunctionFieldEquiv R F).toRingHom.comp ((Spec R).germToFunctionField U).hom

theorem affineOpenToFractionField_injective (U : (Spec R).Opens) [Nonempty U] :
    Function.Injective (affineOpenToFractionField R F U) :=
  (affineFunctionFieldEquiv R F).injective.comp
    ((Spec R).germToFunctionField_injective U)

theorem affineOpenToFractionField_algebraMap (U : (Spec R).Opens) [Nonempty U]
    (r : R) :
    affineOpenToFractionField R F U (algebraMap R Γ(Spec R, U) r) =
      algebraMap R F r := by
  have hg : ((Spec R).germToFunctionField U) (algebraMap R Γ(Spec R, U) r) =
      algebraMap R (Spec R).functionField r := by
    exact congrArg (fun f : R ⟶ (Spec R).functionField => f r)
      (StructureSheaf.algebraMap_germ U _ _)
  change affineFunctionFieldEquiv R F
    (((Spec R).germToFunctionField U) (algebraMap R Γ(Spec R, U) r)) = _
  rw [hg]
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (RingEquiv.refl R) r

theorem affineOpenToFractionField_restrict {U V : (Spec R).Opens}
    [Nonempty U] [Nonempty V] (i : V ⟶ U) (a : Γ(Spec R, U)) :
    affineOpenToFractionField R F V ((Spec R).presheaf.map i.op a) =
      affineOpenToFractionField R F U a := by
  apply congrArg (affineFunctionFieldEquiv R F)
  exact (Spec R).presheaf.germ_res_apply i _ _ a

end Ladic
