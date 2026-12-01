/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleFrameTrivializations

public noncomputable section
universe u v w
namespace Ladic
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type w} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
  (M : SheafOfModules.{u} (frameCoefficientRing R))

theorem moduleFrameTrivialization_one (U : C)
    (x : (moduleLineFrameSheaf R M).obj.obj (op U)) :
    (moduleFrameTrivialization R M U x).hom.val.app (op (Over.mk (𝟙 U)))
      (1 : R.obj.obj (op U)) = x.val := by
  have he : (moduleFrameTrivialization R M U x).hom.val.app (op (Over.mk (𝟙 U)))
      (1 : R.obj.obj (op U)) = M.val.map (𝟙 U).op x.val := by
    dsimp only [moduleFrameTrivialization, Functor.FullyFaithful.preimageIso,
      SheafOfModules.fullyFaithfulForget, PresheafOfModules.isoMk]
    change LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton (R.obj.obj (op U)) (M.val.obj (op U))
        (M.val.map (𝟙 U).op x.val)) (x.property (𝟙 U).op) (1 : R.obj.obj (op U)) = _
    exact (LinearEquiv.ofBijective_apply _ _).trans
      (LinearMap.toSpanSingleton_apply_one _ _ _)
  apply he.trans
  change M.val.presheaf.map (𝟙 U).op x.val = x.val
  simp

end Ladic
