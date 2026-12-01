/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleFrameTrivializations
public import Ladic.TensorLocalSections

@[expose] public noncomputable section

universe u v w
namespace Ladic
open CategoryTheory Opposite MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{max u v})
  (M N : SheafOfModules.{max u v} (frameCoefficientRing R))

/-- The image of a pure tensor in the sheaf tensor product. -/
def moduleLineTensorSection (U : Cᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :
    (moduleTensor (R := R.obj) M N).val.obj U :=
  (moduleTensorUnit (R := R.obj) M N).app U (m ⊗ₜ[R.obj.obj U] n)

theorem moduleLineTensorSection_restrict {U V : Cᵒᵖ} (f : U ⟶ V)
    (m : M.val.obj U) (n : N.val.obj U) :
    (moduleTensor (R := R.obj) M N).val.map f (moduleLineTensorSection R M N U m n) =
      moduleLineTensorSection R M N V (M.val.map f m) (N.val.map f n) :=
  (PresheafOfModules.naturality_apply (moduleTensorUnit (R := R.obj) M N) f
    (m ⊗ₜ[R.obj.obj U] n)).symm.trans
      (congrArg ((moduleTensorUnit (R := R.obj) M N).app V)
        (PresheafOfModules.Monoidal.tensorObj_map_tmul f m n))

theorem moduleLineTensorSection_smul (U : Cᵒᵖ) (a b : R.obj.obj U)
    (m : M.val.obj U) (n : N.val.obj U) :
    moduleLineTensorSection R M N U (a • m) (b • n) =
      (a * b) • moduleLineTensorSection R M N U m n := by
  exact (congrArg ((moduleTensorUnit (R := R.obj) M N).app U)
    (TensorProduct.smul_tmul_smul a b m n)).trans
      (((moduleTensorUnit (R := R.obj) M N).app U).hom.map_smul (a * b)
        (m ⊗ₜ[R.obj.obj U] n))

private theorem spanSingletonEquiv_hom_one
    (A : Type w) [CommRing A] (B : Type w) [AddCommGroup B] [Module A B]
    (b : B) (hb : Function.Bijective (LinearMap.toSpanSingleton A B b)) :
    ((LinearEquiv.ofBijective (LinearMap.toSpanSingleton A B b) hb).toModuleIso).hom
      (1 : A) = b := by
  change LinearEquiv.ofBijective (LinearMap.toSpanSingleton A B b) hb (1 : A) = b
  exact (LinearEquiv.ofBijective_apply (LinearMap.toSpanSingleton A B b) (1 : A)).trans
    (LinearMap.toSpanSingleton_apply_one A B b)

private theorem moduleFrameTrivialization_inv_frame (U : C)
    (p : (moduleLineFrameSheaf R M).obj.obj (op U)) :
    (moduleFrameTrivialization R M U p).inv.val.app (op (Over.mk (𝟙 U))) p.1 =
      (1 : R.obj.obj (op U)) := by
  let e := moduleFrameTrivialization R M U p
  let W : (Over U)ᵒᵖ := op (Over.mk (𝟙 U))
  let t : M.val.obj (op U) := p.1
  have he : e.hom.val.app W (1 : R.obj.obj (op U)) = t := by
    have heval : e.hom.val.app W (1 : R.obj.obj (op U)) =
        (M.val.map (𝟙 U).op t : M.val.obj (op U)) := by
      dsimp only [e, W, moduleFrameTrivialization, Functor.FullyFaithful.preimageIso,
        SheafOfModules.fullyFaithfulForget, PresheafOfModules.isoMk]
      exact spanSingletonEquiv_hom_one (R.obj.obj (op U)) (M.val.obj (op U))
        (M.val.map (𝟙 U).op t) (p.2 (𝟙 U).op)
    have hid : (M.val.map (𝟙 U).op t : M.val.obj (op U)) = t := by
      change M.val.presheaf.map (𝟙 U).op t = t
      simp
    exact heval.trans hid
  exact (congrArg (e.inv.val.app W) he.symm).trans
    (congrArg (fun k => k.val.app W (1 : R.obj.obj (op U))) e.hom_inv_id)

/-- Tensoring two local trivializations gives a frame of the sheaf
tensor, including its sheafification. -/
def moduleTensorLineFrame (U : C)
    (p : (moduleLineFrameSheaf R M).obj.obj (op U))
    (q : (moduleLineFrameSheaf R N).obj.obj (op U)) :
    (moduleLineFrameSheaf R (moduleTensor (R := R.obj) M N)).obj.obj (op U) :=
  moduleFrameOfTrivialization R (moduleTensor (R := R.obj) M N) U
    (moduleTensorLocalTrivialization (R := R.obj) U
      (moduleFrameTrivialization R M U p).symm
      (moduleFrameTrivialization R N U q).symm).symm

/-- This frame is precisely the image of the pure tensor of the two
frames, not a separately chosen frame. -/
theorem moduleTensorLineFrame_val (U : C)
    (p : (moduleLineFrameSheaf R M).obj.obj (op U))
    (q : (moduleLineFrameSheaf R N).obj.obj (op U)) :
    (moduleTensorLineFrame R M N U p q).1 =
      moduleLineTensorSection R M N (op U) p.1 q.1 := by
  let e := moduleTensorLocalTrivialization (R := R.obj) U
    (moduleFrameTrivialization R M U p).symm
    (moduleFrameTrivialization R N U q).symm
  let W : (Over U)ᵒᵖ := op (Over.mk (𝟙 U))
  have hinj : Function.Injective (e.hom.val.app W) :=
    (ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation ((frameCoefficientRing R).over U) W).map e.hom)).injective
  apply hinj
  have hl : e.hom.val.app W (moduleTensorLineFrame R M N U p q).1 =
      (1 : R.obj.obj (op U)) :=
    congrArg (fun k => k.val.app W (1 : R.obj.obj (op U))) e.inv_hom_id
  have hr := moduleTensorLocalTrivialization_tmul (R := R.obj) U
    (moduleFrameTrivialization R M U p).symm
    (moduleFrameTrivialization R N U q).symm W p.1 q.1
  exact hl.trans
    ((hr.trans (congrArg₂ (fun a b : R.obj.obj (op U) => a * b)
      (moduleFrameTrivialization_inv_frame R M U p)
      (moduleFrameTrivialization_inv_frame R N U q))).trans
        (one_mul (1 : R.obj.obj (op U)))).symm

attribute [local irreducible] moduleTensorLineFrame

theorem moduleTensorLineFrame_restrict {U V : C} (f : V ⟶ U)
    (p : (moduleLineFrameSheaf R M).obj.obj (op U))
    (q : (moduleLineFrameSheaf R N).obj.obj (op U)) :
    (moduleLineFrameSheaf R (moduleTensor (R := R.obj) M N)).obj.map f.op
        (moduleTensorLineFrame R M N U p q) =
      moduleTensorLineFrame R M N V
        ((moduleLineFrameSheaf R M).obj.map f.op p)
        ((moduleLineFrameSheaf R N).obj.map f.op q) := by
  apply Subtype.ext
  exact (congrArg (fun t : (moduleTensor (R := R.obj) M N).val.obj (op U) =>
    ((moduleTensor (R := R.obj) M N).val.map f.op t :
      (moduleTensor (R := R.obj) M N).val.obj (op V)))
    (moduleTensorLineFrame_val R M N U p q)).trans
      ((moduleLineTensorSection_restrict R M N f.op p.1 q.1).trans
        (moduleTensorLineFrame_val R M N V
          ((moduleLineFrameSheaf R M).obj.map f.op p)
          ((moduleLineFrameSheaf R N).obj.map f.op q)).symm)

theorem moduleTensorLineFrame_unitAction (U : C)
    (a b : (R.obj.obj (op U))ˣ)
    (p : (moduleLineFrameSheaf R M).obj.obj (op U))
    (q : (moduleLineFrameSheaf R N).obj.obj (op U)) :
    moduleTensorLineFrame R M N U (moduleFrameUnitAction R M (op U) a p)
        (moduleFrameUnitAction R N (op U) b q) =
      moduleFrameUnitAction R (moduleTensor (R := R.obj) M N) (op U) (a * b)
        (moduleTensorLineFrame R M N U p q) := by
  apply Subtype.ext
  let m : M.val.obj (op U) := p.1
  let n : N.val.obj (op U) := q.1
  exact (moduleTensorLineFrame_val R M N U
    (moduleFrameUnitAction R M (op U) a p)
    (moduleFrameUnitAction R N (op U) b q)).trans
    ((moduleLineTensorSection_smul R M N (op U) (a : R.obj.obj (op U))
      (b : R.obj.obj (op U)) m n).trans
      (congrArg (fun z : (moduleTensor (R := R.obj) M N).val.obj (op U) =>
        ((a * b : (R.obj.obj (op U))ˣ) : R.obj.obj (op U)) • z)
        (moduleTensorLineFrame_val R M N U p q).symm))

end Ladic
