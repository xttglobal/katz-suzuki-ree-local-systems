/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineOpenFractionField
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! A specified unit trivialization gives injective generic coordinates on
every nonempty affine open, naturally under all restrictions. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R : CommRingCat.{u}} [IsDomain R]
  {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
  {M : (Spec R).Modules}
  (e : M ≅ SheafOfModules.unit (Spec R).ringCatSheaf)

def affineLineOpenCoordinate (U : (Spec R).Opens) (ω : Γ(M, U)) : Γ(Spec R, U) :=
  e.hom.val.app (.op U) ω

omit [IsDomain R] in
theorem affineLineOpenCoordinate_injective (U : (Spec R).Opens) :
    Function.Injective (affineLineOpenCoordinate e U) := by
  intro x y h
  have hh (z : Γ(M, U)) : e.inv.val.app (.op U) (e.hom.val.app (.op U) z) = z := by
    exact congrArg (fun f : M ⟶ M => f.val.app (.op U) z) e.hom_inv_id
  exact (hh x).symm.trans ((congrArg (e.inv.val.app (.op U)) h).trans (hh y))

omit [IsDomain R] in
theorem affineLineOpenCoordinate_restrict {U V : (Spec R).Opens}
    (i : V ⟶ U) (ω : Γ(M, U)) :
    affineLineOpenCoordinate e V (M.presheaf.map i.op ω) =
      (Spec R).presheaf.map i.op (affineLineOpenCoordinate e U ω) :=
  PresheafOfModules.naturality_apply e.hom.val i.op ω

def affineLineGenericOpenCoordinate (δ : F) (U : (Spec R).Opens) [Nonempty U]
    (ω : Γ(M, U)) : F :=
  δ * affineOpenToFractionField R F U (affineLineOpenCoordinate e U ω)

theorem affineLineGenericOpenCoordinate_injective (δ : F) (hδ : δ ≠ 0)
    (U : (Spec R).Opens) [Nonempty U] :
    Function.Injective (affineLineGenericOpenCoordinate e δ U) := by
  intro x y h
  apply affineLineOpenCoordinate_injective e U
  apply affineOpenToFractionField_injective R F U
  exact mul_left_cancel₀ hδ h

theorem affineLineGenericOpenCoordinate_restrict (δ : F)
    {U V : (Spec R).Opens} [Nonempty U] [Nonempty V]
    (i : V ⟶ U) (ω : Γ(M, U)) :
    affineLineGenericOpenCoordinate e δ V (M.presheaf.map i.op ω) =
      affineLineGenericOpenCoordinate e δ U ω := by
  dsimp only [affineLineGenericOpenCoordinate]
  rw [affineLineOpenCoordinate_restrict, affineOpenToFractionField_restrict]

end Ladic
