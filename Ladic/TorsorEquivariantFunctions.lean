/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsorUnitDifference
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.Sites.Subsheaf

@[expose] public noncomputable section

universe u v
namespace Ladic
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{max u v}) (P : AbelianSheafTorsor (ringUnitsSheaf R))

abbrev torsorFunctionPresheaf : Cᵒᵖ ⥤ Type (max u v) :=
  presheafHom P.carrier.obj (R.obj ⋙ forget CommRingCat)

abbrev torsorFunctionApply {U V : C} (φ : (torsorFunctionPresheaf R P).obj (op U))
    (f : V ⟶ U) (q : P.carrier.obj.obj (op V)) : R.obj.obj (op V) :=
  φ.app (op (Over.mk f)) q

theorem torsorFunctionApply_naturality {U V W : C}
    (φ : (torsorFunctionPresheaf R P).obj (op U)) (f : V ⟶ U) (g : W ⟶ V)
    (q : P.carrier.obj.obj (op V)) :
    R.obj.map g.op (torsorFunctionApply R P φ f q) =
      torsorFunctionApply R P φ (g ≫ f) (P.carrier.obj.map g.op q) := by
  exact (congrArg (fun k => k q)
    (φ.naturality (Over.homMk g : Over.mk (g ≫ f) ⟶ Over.mk f).op)).symm

@[simp] theorem torsorFunctionApply_restrict {U V W : C}
    (φ : (torsorFunctionPresheaf R P).obj (op U)) (f : V ⟶ U) (g : W ⟶ V)
    (q : P.carrier.obj.obj (op W)) :
    torsorFunctionApply R P ((torsorFunctionPresheaf R P).map f.op φ) g q =
      torsorFunctionApply R P φ (g ≫ f) q := rfl

/-- Weight minus one is the convention that recovers the original frame
torsor with its scalar-multiplication action, rather than its inverse. -/
def IsTorsorEquivariantFunction {U : Cᵒᵖ}
    (φ : (torsorFunctionPresheaf R P).obj U) : Prop :=
  ∀ (V : C) (f : V ⟶ U.unop) (a : (R.obj.obj (op V))ˣ)
    (q : P.carrier.obj.obj (op V)),
    torsorFunctionApply R P φ f (P.act (Additive.ofMul a) q) =
      ((a⁻¹ : (R.obj.obj (op V))ˣ) : R.obj.obj (op V)) * torsorFunctionApply R P φ f q

def torsorEquivariantSubfunctor : Subfunctor (torsorFunctionPresheaf R P) where
  obj U := {φ | IsTorsorEquivariantFunction R P φ}
  map := by
    intro U V f φ hφ W g a q
    exact hφ W (g ≫ f.unop) a q

private theorem ringTypes_isSheaf : Presieve.IsSheaf J (R.obj ⋙ forget CommRingCat) :=
  (isSheaf_iff_isSheaf_of_type J _).mp
    (Presheaf.isSheaf_comp_of_isSheaf J R.obj (forget CommRingCat) R.property)

theorem torsorEquivariantSubfunctor_isSheaf :
    Presieve.IsSheaf J (torsorEquivariantSubfunctor R P).toFunctor := by
  have hHom : Presieve.IsSheaf J (torsorFunctionPresheaf R P) :=
    (isSheaf_iff_isSheaf_of_type J _).mp
      ((Presheaf.isSheaf_comp_of_isSheaf J R.obj (forget CommRingCat) R.property).hom
        P.carrier.obj)
  apply (Subfunctor.isSheaf_iff _ hHom).mpr
  intro U φ hφ V f a q
  let S := (torsorEquivariantSubfunctor R P).sieveOfSection φ
  apply ((ringTypes_isSheaf R) (S.pullback f) (J.pullback_stable f hφ)).isSeparatedFor.ext
  intro W g hg
  let b : (R.obj.obj (op W))ˣ := Units.map (R.obj.map g.op).hom.toMonoidHom a
  have he := hg W (𝟙 W) b (P.carrier.obj.map g.op q)
  change torsorFunctionApply R P
      ((torsorFunctionPresheaf R P).map (g ≫ f).op φ) (𝟙 W)
      (P.act (Additive.ofMul b) (P.carrier.obj.map g.op q)) =
    ((b⁻¹ : (R.obj.obj (op W))ˣ) : R.obj.obj (op W)) *
      torsorFunctionApply R P ((torsorFunctionPresheaf R P).map (g ≫ f).op φ)
        (𝟙 W) (P.carrier.obj.map g.op q) at he
  simp only [torsorFunctionApply_restrict, Category.id_comp] at he
  change R.obj.map g.op (torsorFunctionApply R P φ f (P.act (Additive.ofMul a) q)) =
    R.obj.map g.op (((a⁻¹ : (R.obj.obj (op V))ˣ) : R.obj.obj (op V)) *
      torsorFunctionApply R P φ f q)
  rw [torsorFunctionApply_naturality, map_mul, torsorFunctionApply_naturality,
    P.act_naturality]
  exact he

/-- Equivariant functions on a torsor form a sheaf, as a subsheaf of the
internal Hom sheaf. -/
def torsorEquivariantFunctionSheaf : Sheaf J (Type (max u v)) :=
  ⟨(torsorEquivariantSubfunctor R P).toFunctor,
    (isSheaf_iff_isSheaf_of_type J _).mpr (torsorEquivariantSubfunctor_isSheaf R P)⟩

/-- Evaluation at a local torsor section determines an equivariant function. -/
theorem torsorEquivariantFunction_eval_injective {U : C}
    (p : P.carrier.obj.obj (op U)) :
    Function.Injective (fun φ : (torsorEquivariantFunctionSheaf R P).obj.obj (op U) =>
      torsorFunctionApply R P φ.1 (𝟙 U) p) := by
  intro φ ψ h
  apply Subtype.ext
  change (φ.1 : (Over.forget U).op ⋙ P.carrier.obj ⟶
    (Over.forget U).op ⋙ (R.obj ⋙ forget CommRingCat)) = ψ.1
  apply NatTrans.ext
  funext V
  rcases V with ⟨V⟩
  ext q
  let pV := P.carrier.obj.map V.hom.op p
  let a := torsorUnitDifference R P pV q
  have hV : torsorFunctionApply R P φ.1 V.hom pV =
      torsorFunctionApply R P ψ.1 V.hom pV := by
    simpa only [torsorFunctionApply_naturality, Category.comp_id] using
      congrArg (R.obj.map V.hom.op) h
  change torsorFunctionApply R P φ.1 V.hom q = torsorFunctionApply R P ψ.1 V.hom q
  rw [← torsorUnitDifference_act R P pV q, φ.2 V.left V.hom a pV,
    ψ.2 V.left V.hom a pV, hV]

/-- The equivariant function with prescribed value at a local torsor
section. Its value elsewhere is given by the inverse of the unique
translation unit. -/
def torsorEquivariantFunctionOfValue {U : C}
    (p : P.carrier.obj.obj (op U)) (r : R.obj.obj (op U)) :
    (torsorEquivariantFunctionSheaf R P).obj.obj (op U) := by
  let φ : (torsorFunctionPresheaf R P).obj (op U) :=
    { app := fun V => ↾fun q =>
        (↑((torsorUnitDifference R P (P.carrier.obj.map V.unop.hom.op p) q)⁻¹) :
          R.obj.obj (op V.unop.left)) * R.obj.map V.unop.hom.op r
      naturality := by
        intro V W f
        ext q
        have hp : P.carrier.obj.map f.unop.left.op
            (P.carrier.obj.map V.unop.hom.op p) = P.carrier.obj.map W.unop.hom.op p := by
          rw [← comp_apply, ← Functor.map_comp, ← op_comp, Over.w f.unop]
        have hr : R.obj.map f.unop.left.op (R.obj.map V.unop.hom.op r) =
            R.obj.map W.unop.hom.op r := by
          rw [← CommRingCat.comp_apply, ← R.obj.map_comp, ← op_comp, Over.w f.unop]
        change (↑((torsorUnitDifference R P (P.carrier.obj.map W.unop.hom.op p)
            (P.carrier.obj.map f.unop.left.op q))⁻¹) : R.obj.obj (op W.unop.left)) *
              R.obj.map W.unop.hom.op r =
          R.obj.map f.unop.left.op
            ((↑((torsorUnitDifference R P (P.carrier.obj.map V.unop.hom.op p) q)⁻¹) :
              R.obj.obj (op V.unop.left)) * R.obj.map V.unop.hom.op r)
        rw [← hp, torsorUnitDifference_restrict, map_mul, Units.coe_map_inv, hr] <;> rfl }
  refine ⟨φ, ?_⟩
  intro V f a q
  change (↑((torsorUnitDifference R P (P.carrier.obj.map f.op p)
      (P.act (Additive.ofMul a) q))⁻¹) : R.obj.obj (op V)) * R.obj.map f.op r =
    (↑(a⁻¹) : R.obj.obj (op V)) *
      ((↑((torsorUnitDifference R P (P.carrier.obj.map f.op p) q)⁻¹) :
        R.obj.obj (op V)) * R.obj.map f.op r)
  rw [torsorUnitDifference_act_right, mul_inv_rev, Units.val_mul]
  let d : R.obj.obj (op V) := ↑((torsorUnitDifference R P (P.carrier.obj.map f.op p) q)⁻¹)
  let b : R.obj.obj (op V) := ↑(a⁻¹)
  let t : R.obj.obj (op V) := R.obj.map f.op r
  have h : (d * b) * t = b * (d * t) :=
    (mul_assoc d b t).trans (mul_left_comm d b t)
  exact h

@[simp] theorem torsorEquivariantFunctionOfValue_eval {U : C}
    (p : P.carrier.obj.obj (op U)) (r : R.obj.obj (op U)) :
    torsorFunctionApply R P (torsorEquivariantFunctionOfValue R P p r).1 (𝟙 U) p = r := by
  simp [torsorEquivariantFunctionOfValue, torsorFunctionApply]

/-- Evaluation at any local torsor point is a bijection with the structural
ring. This is the local rank-one calculation for the associated line. -/
def torsorEquivariantFunctionEvaluationEquiv {U : C}
    (p : P.carrier.obj.obj (op U)) :
    (torsorEquivariantFunctionSheaf R P).obj.obj (op U) ≃ R.obj.obj (op U) where
  toFun φ := torsorFunctionApply R P φ.1 (𝟙 U) p
  invFun := torsorEquivariantFunctionOfValue R P p
  left_inv φ := torsorEquivariantFunction_eval_injective R P p
    (torsorEquivariantFunctionOfValue_eval R P p _)
  right_inv := torsorEquivariantFunctionOfValue_eval R P p

end Ladic
