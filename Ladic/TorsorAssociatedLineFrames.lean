/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsorAssociatedLine
public import Ladic.ModuleFrameTrivializations

@[expose] public noncomputable section

universe u v
namespace Ladic
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{max u v}) (P : AbelianSheafTorsor (ringUnitsSheaf R))

private theorem associatedLineOver_congr {U V : C}
    (x : torsorFunctionFamily R P (op U)) {f g : V ⟶ U} (h : f = g)
    (q : P.carrier.obj.obj (op V)) : x (Over.mk f) q = x (Over.mk g) q := by
  subst g
  rfl

theorem torsorAssociatedLineEvaluation_restrict {U V : C} (f : V ⟶ U)
    (p : P.carrier.obj.obj (op U)) (x : (torsorAssociatedLine R P).val.obj (op U)) :
    torsorAssociatedLineEvaluation R P (P.carrier.obj.map f.op p)
        ((torsorAssociatedLine R P).val.map f.op x) =
      R.obj.map f.op (torsorAssociatedLineEvaluation R P p x) := by
  exact (associatedLineOver_congr R P x.1 (Category.id_comp f)
    (P.carrier.obj.map f.op p)).trans
      (x.2.1 (Over.mk (𝟙 U)) (Over.mk f) (Over.homMk f) p).symm

/-- A local torsor point gives a frame of its associated module sheaf. -/
def torsorAssociatedLineFrame {U : C} (p : P.carrier.obj.obj (op U)) :
    (moduleLineFrameSheaf R (torsorAssociatedLine R P)).obj.obj (op U) := by
  let x : (torsorAssociatedLine R P).val.obj (op U) :=
    (torsorAssociatedLineEvaluation R P p).symm 1
  refine ⟨x, ?_⟩
  intro V f
  let e := torsorAssociatedLineEvaluation R P (P.carrier.obj.map f p)
  let scale : R.obj.obj V → (torsorAssociatedLine R P).val.obj V :=
    fun r => r • ((torsorAssociatedLine R P).val.map f x : (torsorAssociatedLine R P).val.obj V)
  have h : e ((torsorAssociatedLine R P).val.map f x) = 1 := by
    have hx : torsorAssociatedLineEvaluation R P p x = 1 :=
      (torsorAssociatedLineEvaluation R P p).apply_symm_apply 1
    exact (torsorAssociatedLineEvaluation_restrict R P f.unop p x).trans
      ((congrArg (R.obj.map f) hx).trans (R.obj.map f).hom.map_one)
  have he : scale = e.symm := by
    funext r
    apply e.injective
    change e (r • ((torsorAssociatedLine R P).val.map f x :
      (torsorAssociatedLine R P).val.obj V)) = e (e.symm r)
    rw [e.map_smul, h, smul_eq_mul, mul_one, e.apply_symm_apply]
  change Function.Bijective scale
  rw [he]
  exact e.symm.bijective

/-- Restriction of canonical frames follows the torsor restriction. -/
theorem torsorAssociatedLineFrame_restrict {U V : C} (f : V ⟶ U)
    (p : P.carrier.obj.obj (op U)) :
    (moduleLineFrameSheaf R (torsorAssociatedLine R P)).obj.map f.op
        (torsorAssociatedLineFrame R P p) =
      torsorAssociatedLineFrame R P (P.carrier.obj.map f.op p) := by
  apply Subtype.ext
  apply (torsorAssociatedLineEvaluation R P (P.carrier.obj.map f.op p)).injective
  let x : (torsorAssociatedLine R P).val.obj (op U) :=
    (torsorAssociatedLineEvaluation R P p).symm 1
  have hx : torsorAssociatedLineEvaluation R P p x = 1 :=
    (torsorAssociatedLineEvaluation R P p).apply_symm_apply 1
  exact (torsorAssociatedLineEvaluation_restrict R P f p x).trans
    (((congrArg (R.obj.map f.op) hx).trans (R.obj.map f.op).hom.map_one).trans
      ((torsorAssociatedLineEvaluation R P (P.carrier.obj.map f.op p)).apply_symm_apply 1).symm)

/-- The torsor's local sections supply a cover by rank-one
trivializations of the associated sheaf. -/
def torsorAssociatedLineTrivializationData :
    ModuleLineTrivializationData R (torsorAssociatedLine R P) where
  I := Σ U : C, P.carrier.obj.obj (op U)
  X i := i.1
  coversTop U := by
    apply J.superset_covering _ (P.locally_nonempty U)
    intro V f hf
    obtain ⟨p⟩ := hf
    exact ⟨⟨V, p⟩, ⟨𝟙 V⟩⟩
  trivialization i := moduleFrameTrivialization R (torsorAssociatedLine R P) i.1
    (torsorAssociatedLineFrame R P i.2)

theorem torsorAssociatedLineFrame_equivariant {U : C}
    (a : (R.obj.obj (op U))ˣ) (p : P.carrier.obj.obj (op U)) :
    torsorAssociatedLineFrame R P (P.act (Additive.ofMul a) p) =
      moduleFrameUnitAction R (torsorAssociatedLine R P) (op U) a
        (torsorAssociatedLineFrame R P p) := by
  apply Subtype.ext
  apply (torsorAssociatedLineEvaluation R P (P.act (Additive.ofMul a) p)).injective
  let x : (torsorAssociatedLine R P).val.obj (op U) := (torsorAssociatedLineFrame R P p).1
  have hx : torsorAssociatedLineEvaluation R P p x = 1 :=
    (torsorAssociatedLineEvaluation R P p).apply_symm_apply 1
  let e := torsorAssociatedLineEvaluation R P (P.act (Additive.ofMul a) p)
  let t : R.obj.obj (op U) := x.1 (Over.mk (𝟙 U)) (P.act (Additive.ofMul a) p)
  have ht : t = (↑(a⁻¹) : R.obj.obj (op U)) * torsorAssociatedLineEvaluation R P p x :=
    x.2.2 (Over.mk (𝟙 U)) a p
  have hone : (a : R.obj.obj (op U)) * t = 1 := by
    rw [ht, hx, mul_one, a.mul_inv]
  have he : e ((a : R.obj.obj (op U)) • x) = 1 :=
    (e.map_smul (a : R.obj.obj (op U)) x).trans hone
  exact (e.apply_symm_apply 1).trans he.symm

/-- The canonical map from a torsor to the frame torsor of its associated
line is an equivariant morphism of sheaves. -/
def torsorAssociatedLineFrameHom :
    AbelianSheafTorsor.Hom P
      (moduleFrameTorsor R (torsorAssociatedLine R P) (torsorAssociatedLineTrivializationData R P)) where
  hom := ⟨{
    app := fun U => ↾fun p => torsorAssociatedLineFrame R P p
    naturality := by
      intro U V f
      ext p
      exact (torsorAssociatedLineFrame_restrict R P f.unop p).symm }⟩
  equivariant {U} a p := torsorAssociatedLineFrame_equivariant R P
    ((a : Additive ((R.obj.obj U)ˣ)).toMul) p

/-- Recovery of the original torsor by frames of its associated locally
rank-one module sheaf. The isomorphism is proved by local sections and
simple transitivity, not postulated. -/
def torsorAssociatedLineFrameIso :
    P.carrier ≅ (moduleLineFrameSheaf R (torsorAssociatedLine R P)) :=
  (torsorAssociatedLineFrameHom R P).toIso

end Ladic
