/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleFrameTrivializations

@[expose] public noncomputable section

universe u v w
namespace Ladic
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type w} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
  (M : SheafOfModules.{u} (frameCoefficientRing R))

/-- Coordinates of a module section in a rank-one frame. -/
def moduleLineFrameCoordinate {U : Cᵒᵖ}
    (p : (moduleLineFrameSheaf R M).obj.obj U) :
    M.val.obj U ≃ₗ[R.obj.obj U] R.obj.obj U :=
  (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton (R.obj.obj U) (M.val.obj U) (p.1 : M.val.obj U))
    (IsSheafModuleFrame.self R M p.2)).symm

/-- Scalar evaluation in a frame, with the module carrier fixed before
its scalar multiplication is elaborated. -/
def moduleLineFrameScale {U : Cᵒᵖ}
    (p : (moduleLineFrameSheaf R M).obj.obj U) (r : R.obj.obj U) : M.val.obj U :=
  let t : M.val.obj U := p.1
  r • t

theorem moduleLineFrameCoordinate_smul_frame {U : Cᵒᵖ}
    (p : (moduleLineFrameSheaf R M).obj.obj U) (m : M.val.obj U) :
    moduleLineFrameScale R M p (moduleLineFrameCoordinate R M p m) = m :=
  (moduleLineFrameCoordinate R M p).symm_apply_apply m

theorem moduleLineFrameCoordinate_eq_of_smul {U : Cᵒᵖ}
    (p : (moduleLineFrameSheaf R M).obj.obj U) (m : M.val.obj U)
    (r : R.obj.obj U) (h : moduleLineFrameScale R M p r = m) :
    moduleLineFrameCoordinate R M p m = r := by
  apply (moduleLineFrameCoordinate R M p).symm.injective
  exact (moduleLineFrameCoordinate_smul_frame R M p m).trans h.symm

/-- Coordinates commute with every restriction of both frame and section. -/
theorem moduleLineFrameCoordinate_restrict {U V : Cᵒᵖ} (f : U ⟶ V)
    (p : (moduleLineFrameSheaf R M).obj.obj U) (m : M.val.obj U) :
    moduleLineFrameCoordinate R M ((moduleLineFrameSheaf R M).obj.map f p)
        (M.val.map f m) = R.obj.map f (moduleLineFrameCoordinate R M p m) := by
  apply moduleLineFrameCoordinate_eq_of_smul
  let c : R.obj.obj U := moduleLineFrameCoordinate R M p m
  let t : M.val.obj U := p.1
  exact (M.val.map_smul f c t).symm.trans
    (congrArg (fun x : M.val.obj U => (M.val.map f x : M.val.obj V))
      (moduleLineFrameCoordinate_smul_frame R M p m))

/-- Changing a frame by a unit multiplies coordinates by its inverse. -/
theorem moduleLineFrameCoordinate_unitAction {U : Cᵒᵖ}
    (a : (R.obj.obj U)ˣ) (p : (moduleLineFrameSheaf R M).obj.obj U)
    (m : M.val.obj U) :
    moduleLineFrameCoordinate R M (moduleFrameUnitAction R M U a p) m =
      (↑(a⁻¹) : R.obj.obj U) * moduleLineFrameCoordinate R M p m := by
  apply moduleLineFrameCoordinate_eq_of_smul
  let c : R.obj.obj U := moduleLineFrameCoordinate R M p m
  let t : M.val.obj U := p.1
  change ((↑(a⁻¹) : R.obj.obj U) * c) • ((a : R.obj.obj U) • t) = m
  have hc : ((↑(a⁻¹) : R.obj.obj U) * c) * (a : R.obj.obj U) = c := by
    calc
      _ = ((↑(a⁻¹) : R.obj.obj U) * (a : R.obj.obj U)) * c := by ac_rfl
      _ = c := by rw [a.inv_mul, one_mul]
  rw [smul_smul, hc]
  exact moduleLineFrameCoordinate_smul_frame R M p m

end Ladic
