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
  {M N : SheafOfModules.{u} (frameCoefficientRing R)} (e : M ≅ N)

/-- A module-sheaf isomorphism sends rank-one frames to frames. -/
theorem isSheafModuleFrame_map_iso {U : Cᵒᵖ} {x : M.val.obj U}
    (hx : IsSheafModuleFrame R M U x) :
    IsSheafModuleFrame R N U (e.hom.val.app U x) := by
  intro V f
  let y : M.val.obj V := M.val.map f x
  let z : N.val.obj V := e.hom.val.app V y
  let k : M.val.obj V → N.val.obj V := e.hom.val.app V
  have hk : Function.Bijective k :=
    ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation (frameCoefficientRing R) V).map e.hom)
  have hnat : (N.val.map f (e.hom.val.app U x) : N.val.obj V) = z :=
    (PresheafOfModules.naturality_apply e.hom.val f x).symm
  have hz : @IsModuleFrame (R.obj.obj V) (N.val.obj V) inferInstance
      (N.val.obj V).isAddCommGroup (N.val.obj V).isModule z := by
    let scale : R.obj.obj V → N.val.obj V := fun r => r • z
    have he : scale = k ∘ (fun r : R.obj.obj V => r • y) := by
      funext r
      exact ((e.hom.val.app V).hom.map_smul r y).symm
    change Function.Bijective scale
    rw [he]
    exact hk.comp (hx f)
  exact hnat.symm ▸ hz

/-- The induced morphism on frame sheaves. -/
def moduleLineFrameIsoMap : moduleLineFrameSheaf R M ⟶ moduleLineFrameSheaf R N where
  hom :=
    { app := fun U => ↾fun x =>
        ⟨e.hom.val.app U x.1, isSheafModuleFrame_map_iso R e x.2⟩
      naturality := by
        intro U V f
        ext x
        apply Subtype.ext
        exact PresheafOfModules.naturality_apply e.hom.val f x.1 }

theorem moduleLineFrameIsoMap_equivariant (U : Cᵒᵖ) (a : (R.obj.obj U)ˣ)
    (x : (moduleLineFrameSheaf R M).obj.obj U) :
    (moduleLineFrameIsoMap R e).hom.app U (moduleFrameUnitAction R M U a x) =
      moduleFrameUnitAction R N U a ((moduleLineFrameIsoMap R e).hom.app U x) := by
  apply Subtype.ext
  let x' : M.val.obj U := x.1
  have h := (e.hom.val.app U).hom.map_smul (a : R.obj.obj U) x'
  exact h

/-- A module-sheaf isomorphism yields an equivariant morphism of its
structural-unit frame torsors, independent of the chosen covers. -/
def moduleLineFrameIsoTorsorHom
    (qM : ModuleLineTrivializationData R M) (qN : ModuleLineTrivializationData R N) :
    AbelianSheafTorsor.Hom (moduleFrameTorsor R M qM) (moduleFrameTorsor R N qN) where
  hom := moduleLineFrameIsoMap R e
  equivariant {U} a x := moduleLineFrameIsoMap_equivariant R e U
    ((a : Additive ((R.obj.obj U)ˣ)).toMul) x

end Ladic
