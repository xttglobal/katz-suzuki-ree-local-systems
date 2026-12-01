/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleLineFrameCoordinates
public import Ladic.TorsorAssociatedLineFrames

@[expose] public noncomputable section

universe u v
namespace Ladic
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{max u v})
  (M : SheafOfModules.{max u v} (frameCoefficientRing R))
  (q : ModuleLineTrivializationData R M)

/-- A section supplies compatible weight-minus-one functions on all its
local frames, by taking its coefficient in each frame. -/
def moduleFrameTorsorRecoverySection (U : Cᵒᵖ) (m : M.val.obj U) :
    torsorAssociatedLineSections R (moduleFrameTorsor R M q) U := by
  refine ⟨fun V p => moduleLineFrameCoordinate R M p (M.val.map V.hom.op m), ?_, ?_⟩
  · intro V W f p
    have hc : (M.val.map f.left.op (M.val.map V.hom.op m) :
        M.val.obj (op W.left)) = M.val.map W.hom.op m := by
      rw [← M.val.map_comp_apply, ← op_comp, Over.w f]
    exact (moduleLineFrameCoordinate_restrict R M f.left.op p
      (M.val.map V.hom.op m)).symm.trans
        (congrArg (moduleLineFrameCoordinate R M
          ((moduleLineFrameSheaf R M).obj.map f.left.op p)) hc)
  · intro V a p
    exact moduleLineFrameCoordinate_unitAction R M a p (M.val.map V.hom.op m)

/-- The coordinate assignment is linear over the structure ring. -/
def moduleFrameTorsorRecoveryLinear (U : Cᵒᵖ) :
    M.val.obj U →ₗ[R.obj.obj U]
      torsorAssociatedLineSections R (moduleFrameTorsor R M q) U where
  toFun := moduleFrameTorsorRecoverySection R M q U
  map_add' m n := by
    apply Subtype.ext
    funext V p
    exact (congrArg (moduleLineFrameCoordinate R M p) ((M.val.map V.hom.op).hom.map_add m n)).trans
      ((moduleLineFrameCoordinate R M p).map_add _ _)
  map_smul' r m := by
    apply Subtype.ext
    funext V p
    let z : M.val.obj (op V.left) := M.val.map V.hom.op m
    let c : R.obj.obj (op V.left) := R.obj.map V.hom.op r
    exact (congrArg (moduleLineFrameCoordinate R M p) (M.val.map_smul V.hom.op r m)).trans
      ((moduleLineFrameCoordinate R M p).map_smul c z)

/-- The module-sheaf map from a line to the line associated to its
structural-unit frame torsor. -/
def moduleFrameTorsorRecoveryMap :
    M ⟶ torsorAssociatedLine R (moduleFrameTorsor R M q) where
  val :=
    { app := fun U => by
        change ModuleCat.of (R.obj.obj U) (M.val.obj U) ⟶
          ModuleCat.of (R.obj.obj U)
            (torsorAssociatedLineSections R (moduleFrameTorsor R M q) U)
        exact ModuleCat.ofHom (moduleFrameTorsorRecoveryLinear R M q U)
      naturality := by
        intro U V f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        apply Subtype.ext
        funext W p
        exact congrArg (moduleLineFrameCoordinate R M p)
          (M.val.map_comp_apply f W.hom.op m).symm }

/-- Evaluating the coordinate function at a frame returns the ordinary
coefficient of the given section in that frame. -/
theorem moduleFrameTorsorRecoveryMap_evaluation {U : C}
    (p : (moduleLineFrameSheaf R M).obj.obj (op U)) (m : M.val.obj (op U)) :
    torsorAssociatedLineEvaluation R (moduleFrameTorsor R M q) p
      ((moduleFrameTorsorRecoveryMap R M q).val.app (op U) m) =
        moduleLineFrameCoordinate R M p m := by
  have hi : (M.val.map (𝟙 (op U)) m : M.val.obj (op U)) = m := by
    change M.val.presheaf.map (𝟙 (op U)) m = m
    simp
  exact congrArg (moduleLineFrameCoordinate R M p) hi

/-- On every object admitting a frame the recovery map is bijective,
by the proved evaluation equivalence for associated lines. -/
theorem moduleFrameTorsorRecoveryMap_bijective {U : C}
    (p : (moduleLineFrameSheaf R M).obj.obj (op U)) :
    Function.Bijective ((moduleFrameTorsorRecoveryMap R M q).val.app (op U)) := by
  let e := torsorAssociatedLineEvaluation R (moduleFrameTorsor R M q) p
  let c := moduleLineFrameCoordinate R M p
  constructor
  · intro m n h
    apply c.injective
    exact (moduleFrameTorsorRecoveryMap_evaluation R M q p m).symm.trans
      ((congrArg e h).trans (moduleFrameTorsorRecoveryMap_evaluation R M q p n))
  · intro y
    refine ⟨c.symm (e y), ?_⟩
    apply e.injective
    exact (moduleFrameTorsorRecoveryMap_evaluation R M q p _).trans (c.apply_symm_apply (e y))

end Ladic
