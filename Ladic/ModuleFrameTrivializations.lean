/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleLineFrameSheaf
public import Ladic.AbelianSheafTorsor
public import Ladic.KummerSheafStructure
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public noncomputable section

universe u v w
namespace Ladic
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type w} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
  (M : SheafOfModules.{u} (frameCoefficientRing R))

/-- A frame gives the isomorphism from the rank-one free module on the
slice site to the restricted module sheaf. -/
def moduleFrameTrivialization (U : C) (x : (moduleLineFrameSheaf R M).obj.obj (op U)) :
    SheafOfModules.unit ((frameCoefficientRing R).over U) ≅ M.over U :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk
      (fun V => (LinearEquiv.ofBijective
        (LinearMap.toSpanSingleton (R.obj.obj (op V.unop.left))
          (M.val.obj (op V.unop.left)) (M.val.map V.unop.hom.op x.1))
        (x.2 V.unop.hom.op)).toModuleIso)
      (by
        intro V W f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        change R.obj.map f.unop.left.op r •
            (M.val.map W.unop.hom.op x.1 : M.val.obj (op W.unop.left)) =
          (M.val.map f.unop.left.op
            (r • (M.val.map V.unop.hom.op x.1 : M.val.obj (op V.unop.left))) :
              M.val.obj (op W.unop.left))
        have hc : (M.val.map f.unop.left.op
            (M.val.map V.unop.hom.op x.1 : M.val.obj (op V.unop.left)) :
              M.val.obj (op W.unop.left)) = M.val.map W.unop.hom.op x.1 := by
          rw [← M.val.map_comp_apply, ← op_comp, Over.w f.unop]
        exact (congrArg (fun z : M.val.obj (op W.unop.left) =>
          R.obj.map f.unop.left.op r • z) hc.symm).trans
            (M.val.map_smul f.unop.left.op r
              (M.val.map V.unop.hom.op x.1 : M.val.obj (op V.unop.left))).symm))

/-- Evaluate a module-sheaf trivialization at one to obtain a frame.
Naturality ensures it remains a basis on every refinement. -/
def moduleFrameOfTrivialization (U : C)
    (e : SheafOfModules.unit ((frameCoefficientRing R).over U) ≅ M.over U) :
    (moduleLineFrameSheaf R M).obj.obj (op U) := by
  let x : M.val.obj (op U) := e.hom.val.app (op (Over.mk (𝟙 U))) (1 : R.obj.obj (op U))
  refine ⟨x, ?_⟩
  intro V f
  let T : Over U := Over.mk f.unop
  let z : M.val.obj V := e.hom.val.app (op T) (1 : R.obj.obj V)
  let scale : R.obj.obj V → M.val.obj V := fun r => r • z
  have hn : (M.val.map f x : M.val.obj V) = z := by
    have h : e.hom.val.app (op T) (R.obj.map f (1 : R.obj.obj (op U))) =
        (M.val.map f x : M.val.obj V) :=
      PresheafOfModules.naturality_apply e.hom.val
        ((Over.homMk f.unop : T ⟶ Over.mk (𝟙 U))).op
        (1 : R.obj.obj (op U))
    exact h.symm.trans (congrArg (e.hom.val.app (op T)) (R.obj.map f).hom.map_one)
  rw [hn]
  have hb : Function.Bijective (e.hom.val.app (op T) : R.obj.obj V → M.val.obj V) :=
    ConcreteCategory.bijective_of_isIso
      ((SheafOfModules.evaluation ((frameCoefficientRing R).over U) (op T)).map e.hom)
  have he : scale =
      (e.hom.val.app (op T) : R.obj.obj V → M.val.obj V) := by
    funext r
    exact ((e.hom.val.app (op T)).hom.map_smul r (1 : R.obj.obj V)).symm.trans
      (congrArg (e.hom.val.app (op T)) (mul_one r))
  change Function.Bijective scale
  rw [he]
  exact hb

/-- Local rank-one trivializations are isomorphisms of module sheaves on a
family covering the final sheaf. This is the usual invertible-sheaf
condition, without assuming a global basis. -/
structure ModuleLineTrivializationData where
  I : Type w
  X : I → C
  coversTop : J.CoversTop X
  trivialization (i : I) :
    SheafOfModules.unit ((frameCoefficientRing R).over (X i)) ≅ M.over (X i)

theorem moduleLineFrameSheaf_locally_nonempty (q : ModuleLineTrivializationData R M) (U : C) :
    sheafSectionsSieve (moduleLineFrameSheaf R M) U ∈ J U := by
  apply J.superset_covering _ (q.coversTop U)
  rintro V f ⟨i, ⟨g⟩⟩
  exact ⟨(moduleLineFrameSheaf R M).obj.map g.op
    (moduleFrameOfTrivialization R M (q.X i) (q.trivialization i))⟩

/-- The torsor of trivializations of a locally rank-one module sheaf,
under the structural unit sheaf. -/
def moduleFrameTorsor (q : ModuleLineTrivializationData R M) :
    AbelianSheafTorsor (ringUnitsSheaf R) where
  carrier := moduleLineFrameSheaf R M
  act {U} a x := moduleFrameUnitAction R M U
    ((a : Additive ((R.obj.obj U)ˣ)).toMul) x
  zero_act {U} x := moduleFrameUnitAction_one R M U x
  add_act {U} a b x := moduleFrameUnitAction_mul R M U
    ((a : Additive ((R.obj.obj U)ˣ)).toMul) ((b : Additive ((R.obj.obj U)ˣ)).toMul) x
  act_naturality {U V} f a x := moduleFrameUnitAction_restrict R M f
    ((a : Additive ((R.obj.obj U)ˣ)).toMul) x
  existsUnique_act {U} x y := by
    obtain ⟨a, ha, hau⟩ := moduleFrameUnitAction_existsUnique R M U x y
    refine ⟨Additive.ofMul a, ha, ?_⟩
    intro b hb
    exact congrArg (Additive.ofMul : (R.obj.obj U)ˣ → Additive ((R.obj.obj U)ˣ))
      (hau ((b : Additive ((R.obj.obj U)ˣ)).toMul) hb)
  locally_nonempty := moduleLineFrameSheaf_locally_nonempty R M q

open AlgebraicGeometry in
/-- Specialization to structure-ring modules on the scheme pro-etale site;
the acting group is the already constructed geometric Gm. -/
def proetaleModuleFrameTorsor (X : Scheme.{u})
    (M : SheafOfModules.{u} (frameCoefficientRing (proetaleStructureRing X)))
    (q : ModuleLineTrivializationData (proetaleStructureRing X) M) :
    AbelianSheafTorsor (proetaleMultiplicativeGroup X) :=
  moduleFrameTorsor (proetaleStructureRing X) M q

end Ladic
