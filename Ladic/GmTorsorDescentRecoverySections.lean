/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsorAssociatedLine
public import Mathlib.CategoryTheory.Sites.IsSheafFor

/-! Recovery of associated-line sections from a local scalar satisfying its
inverse-unit transition equation. This is sheaf descent, not an assumed
identification with an algebraic module. -/

@[expose] public noncomputable section
open CategoryTheory Opposite
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{max u v}) (P : AbelianSheafTorsor (ringUnitsSheaf R))

/-- Restriction followed by evaluation at a restricted frame is scalar
restriction of the original value. -/
theorem associatedFunctionEvaluation_restrict {U V : C} (f : V ⟶ U)
    (p : P.carrier.obj.obj (op U))
    (x : (torsorEquivariantFunctionSheaf R P).obj.obj (op U)) :
    torsorFunctionApply R P
      ((torsorEquivariantFunctionSheaf R P).obj.map f.op x).1
      (𝟙 V) (P.carrier.obj.map f.op p) =
    R.obj.map f.op (torsorFunctionApply R P x.1 (𝟙 U) p) := by
  change torsorFunctionApply R P x.1 ((𝟙 V) ≫ f)
      (P.carrier.obj.map f.op p) = _
  exact (congrArg (fun k : V ⟶ U => torsorFunctionApply R P x.1 k
    (P.carrier.obj.map f.op p))
      ((Category.id_comp f).trans (Category.comp_id f).symm)).trans
    (torsorFunctionApply_naturality R P x.1 (𝟙 U) f p).symm

/-- Changing the chosen frame from p to q multiplies its scalar coordinate
by the inverse of the unit carrying p to q. -/
theorem associatedFunctionEvaluation_transition {U : C}
    (p q : P.carrier.obj.obj (op U))
    (x : (torsorEquivariantFunctionSheaf R P).obj.obj (op U)) :
    torsorFunctionApply R P x.1 (𝟙 U) q =
      (↑((torsorUnitDifference R P p q)⁻¹) : R.obj.obj (op U)) *
        torsorFunctionApply R P x.1 (𝟙 U) p := by
  calc
    _ = torsorFunctionApply R P x.1 (𝟙 U)
        (P.act (Additive.ofMul (torsorUnitDifference R P p q)) p) :=
      congrArg (torsorFunctionApply R P x.1 (𝟙 U))
        (torsorUnitDifference_act R P p q).symm
    _ = _ := x.2 U (𝟙 U) (torsorUnitDifference R P p q) p

/-- The exact matching equation for a scalar expressed in one local frame.
It is imposed on pairs of arrows above the base object. -/
def AssociatedScalarMatches {U V : C} (f : V ⟶ U)
    (p : P.carrier.obj.obj (op V)) (r : R.obj.obj (op V)) : Prop :=
  ∀ {W : C} (g₁ g₂ : W ⟶ V), g₁ ≫ f = g₂ ≫ f →
    R.obj.map g₂.op r =
      (↑((torsorUnitDifference R P
        (P.carrier.obj.map g₁.op p) (P.carrier.obj.map g₂.op p))⁻¹) :
          R.obj.obj (op W)) * R.obj.map g₁.op r

/-- The scalar equation is precisely equality of the associated-line
sections on overlaps, rather than a separate descent hypothesis. -/
theorem associatedScalarMatches_iff {U V : C} (f : V ⟶ U)
    (p : P.carrier.obj.obj (op V)) (r : R.obj.obj (op V)) :
    AssociatedScalarMatches R P f p r ↔
      ∀ {W : C} (g₁ g₂ : W ⟶ V), g₁ ≫ f = g₂ ≫ f →
        (torsorEquivariantFunctionSheaf R P).obj.map g₁.op
          (torsorEquivariantFunctionOfValue R P p r) =
        (torsorEquivariantFunctionSheaf R P).obj.map g₂.op
          (torsorEquivariantFunctionOfValue R P p r) := by
  let t := torsorEquivariantFunctionOfValue R P p r
  have hv {W : C} (g : W ⟶ V) :
      torsorFunctionApply R P
        ((torsorEquivariantFunctionSheaf R P).obj.map g.op t).1
        (𝟙 W) (P.carrier.obj.map g.op p) = R.obj.map g.op r := by
    rw [associatedFunctionEvaluation_restrict, torsorEquivariantFunctionOfValue_eval]
  have ht {W : C} (g₁ g₂ : W ⟶ V) :
      torsorFunctionApply R P
        ((torsorEquivariantFunctionSheaf R P).obj.map g₁.op t).1
        (𝟙 W) (P.carrier.obj.map g₂.op p) =
      (↑((torsorUnitDifference R P
        (P.carrier.obj.map g₁.op p) (P.carrier.obj.map g₂.op p))⁻¹) :
          R.obj.obj (op W)) * R.obj.map g₁.op r :=
    (associatedFunctionEvaluation_transition R P
      (P.carrier.obj.map g₁.op p) (P.carrier.obj.map g₂.op p)
      ((torsorEquivariantFunctionSheaf R P).obj.map g₁.op t)).trans
        (congrArg (fun z : R.obj.obj (op W) =>
          (↑((torsorUnitDifference R P
            (P.carrier.obj.map g₁.op p) (P.carrier.obj.map g₂.op p))⁻¹) :
              R.obj.obj (op W)) * z) (hv g₁))
  constructor
  · intro h W g₁ g₂ he
    apply torsorEquivariantFunction_eval_injective R P (P.carrier.obj.map g₂.op p)
    exact (ht g₁ g₂).trans ((h g₁ g₂ he).symm.trans (hv g₂).symm)
  · intro h W g₁ g₂ he
    have hh := congrArg (fun x : (torsorEquivariantFunctionSheaf R P).obj.obj (op W) =>
      torsorFunctionApply R P x.1 (𝟙 W) (P.carrier.obj.map g₂.op p)) (h g₁ g₂ he)
    exact (hv g₂).symm.trans (hh.symm.trans (ht g₁ g₂))

/-- Unique recovery on any covering trivialization: every matching scalar
is the coordinate of exactly one associated-line section. -/
theorem associatedLine_recover_scalar {U V : C} (f : V ⟶ U)
    (hf : Sieve.generate (Presieve.singleton f) ∈ J U)
    (p : P.carrier.obj.obj (op V)) (r : R.obj.obj (op V))
    (hr : AssociatedScalarMatches R P f p r) :
    ∃! x : (torsorEquivariantFunctionSheaf R P).obj.obj (op U),
      torsorFunctionApply R P
        ((torsorEquivariantFunctionSheaf R P).obj.map f.op x).1 (𝟙 V) p = r := by
  let F := torsorEquivariantFunctionSheaf R P
  have hF := (isSheaf_iff_isSheaf_of_type J F.obj).mp F.property
  obtain ⟨x, hx, hu⟩ := (Presieve.isSheafFor_singleton (P := F.obj)).mp
    (hF.isSheafFor _ hf) (torsorEquivariantFunctionOfValue R P p r)
    ((associatedScalarMatches_iff R P f p r).mp hr)
  refine ⟨x, ?_, ?_⟩
  · exact (congrArg (fun z : F.obj.obj (op V) =>
      torsorFunctionApply R P z.1 (𝟙 V) p) hx).trans
        (torsorEquivariantFunctionOfValue_eval R P p r)
  · intro y hy
    apply hu y
    apply torsorEquivariantFunction_eval_injective R P p
    exact hy.trans (torsorEquivariantFunctionOfValue_eval R P p r).symm

/-- The recovered objects above are the module-valued sections of the
associated line via its established section equivalence. -/
theorem associatedModuleLine_recover_scalar {U V : C} (f : V ⟶ U)
    (hf : Sieve.generate (Presieve.singleton f) ∈ J U)
    (p : P.carrier.obj.obj (op V)) (r : R.obj.obj (op V))
    (hr : AssociatedScalarMatches R P f p r) :
    ∃! x : torsorAssociatedLineSections R P (op U),
      torsorFunctionApply R P
        ((torsorEquivariantFunctionSheaf R P).obj.map f.op
          (torsorAssociatedLineSectionsEquiv R P (op U) x)).1 (𝟙 V) p = r := by
  obtain ⟨x, hx, hu⟩ := associatedLine_recover_scalar R P f hf p r hr
  let e := torsorAssociatedLineSectionsEquiv R P (op U)
  refine ⟨e.symm x, ?_, ?_⟩
  · exact (congrArg (fun z : (torsorEquivariantFunctionSheaf R P).obj.obj (op U) =>
      torsorFunctionApply R P
        ((torsorEquivariantFunctionSheaf R P).obj.map f.op z).1 (𝟙 V) p)
      (e.apply_symm_apply x)).trans hx
  · intro y hy
    apply e.injective
    exact (hu (e y) hy).trans (e.apply_symm_apply x).symm

end Ladic
