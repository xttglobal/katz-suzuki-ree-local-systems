/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleAdjunctionCounit

/-! The ringed-site counit is invertible on a structural line. This uses the
adjunction triangle and the proved structural-unit comparison, without
introducing a finite-product presentation of the line. -/

@[expose] public noncomputable section
universe u₁ v₁ u₂ v₂ u
namespace Ladic
open CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  [F.IsContinuous J K] [F.Final]
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R) [IsIso φ]
  [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint]

theorem moduleAdjunctionCounit_line_isIso :
    IsIso ((SheafOfModules.pullbackPushforwardAdjunction φ).counit.app
      (SheafOfModules.unit R)) := by
  let A := SheafOfModules.pullbackPushforwardAdjunction φ
  let e := asIso (SheafOfModules.pullbackObjUnitToUnit φ)
  haveI := moduleAdjunctionUnit_line_isIso φ
  haveI : IsIso (A.counit.app ((SheafOfModules.pullback φ).obj (SheafOfModules.unit S))) :=
    IsIso.of_isIso_fac_left (A.left_triangle_components (SheafOfModules.unit S))
  exact IsIso.of_isIso_fac_left (A.counit.naturality e.hom)

theorem moduleAdjunctionCounit_isIso_of_iso_line
    (N : SheafOfModules.{u} R) (e : N ≅ SheafOfModules.unit R) :
    IsIso ((SheafOfModules.pullbackPushforwardAdjunction φ).counit.app N) := by
  haveI := moduleAdjunctionCounit_line_isIso φ
  exact IsIso.of_isIso_fac_right
    ((SheafOfModules.pullbackPushforwardAdjunction φ).counit.naturality e.hom).symm

end Ladic
