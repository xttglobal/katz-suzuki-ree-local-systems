/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleGeometricFiber
public import Ladic.PadicCoefficientSystem
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Types.ColimitType

/-! The finite-etale geometric section stalk of a coefficient sheaf is the
section colimit over original pointed finite-etale neighborhoods. The
fundamental group acts on this colimit by its action on those same geometric
cover points. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The original finite-etale scheme cover, regarded as a pro-etale site object. -/
def finiteEtaleToProetale (X : Scheme.{u}) : FiniteEtaleOver X ⥤ X.ProEt where
  obj Y := by
    letI : Etale Y.hom := Y.prop.2
    exact ProEt.mk Y.hom
  map a := MorphismProperty.Over.homMk a.hom.left (MorphismProperty.Over.w a)
  map_id Y := by
    apply MorphismProperty.Over.Hom.ext
    rfl
  map_comp a b := by
    apply MorphismProperty.Over.Hom.ext
    rfl

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω]
  (η : Spec (.of Ω) ⟶ X)

/-- The section diagram indexed by original geometric cover points. -/
def finiteEtalePresheafStalkDiagram (P : (FiniteEtaleOver X)ᵒᵖ ⥤ Type u) :
    (finiteEtaleGeometricFiber η).Elementsᵒᵖ ⥤ Type u :=
  (CategoryOfElements.π (finiteEtaleGeometricFiber η)).op ⋙ P

/-- A section colimit, with its original pointed-neighborhood index. -/
def finiteEtalePresheafGeometricStalk (P : (FiniteEtaleOver X)ᵒᵖ ⥤ Type u) : Type (u + 1) :=
  (finiteEtalePresheafStalkDiagram η P).ColimitType

variable {K : Type u} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]

def finiteEtaleCoefficientSheafPresheaf
    (M : SheafOfModules.{u} (coefficientRing X K)) :
    (FiniteEtaleOver X)ᵒᵖ ⥤ Type u :=
  (finiteEtaleToProetale X).op ⋙ M.val.presheaf ⋙ forget AddCommGrpCat

/-- This is the coefficient sheaf's finite-etale geometric stalk; it is
formed from its real section and restriction maps. -/
def finiteEtaleCoefficientSheafGeometricStalk
    (M : SheafOfModules.{u} (coefficientRing X K)) : Type (u + 1) :=
  finiteEtalePresheafGeometricStalk η (finiteEtaleCoefficientSheafPresheaf M)

variable [IsSepClosed Ω]

def finiteEtalePresheafStalkActionCocone
    (P : (FiniteEtaleOver X)ᵒᵖ ⥤ Type u) (α : FiniteEtaleFundamentalGroup η) :
    (finiteEtalePresheafStalkDiagram η P).CoconeTypes where
  pt := finiteEtalePresheafGeometricStalk η P
  ι j s := (finiteEtalePresheafStalkDiagram η P).ιColimitType
    (op ⟨j.unop.1, α.hom.app j.unop.1 j.unop.2⟩) s
  ι_naturality {j j'} f := by
    funext s
    exact (finiteEtalePresheafStalkDiagram η P).ιColimitType_map
      ((CategoryOfElements.map α.hom).op.map f) s

def finiteEtalePresheafStalkPointAction
    (P : (FiniteEtaleOver X)ᵒᵖ ⥤ Type u) (α : FiniteEtaleFundamentalGroup η) :
    finiteEtalePresheafGeometricStalk η P → finiteEtalePresheafGeometricStalk η P :=
  (finiteEtalePresheafStalkDiagram η P).descColimitType
    (finiteEtalePresheafStalkActionCocone η P α)

theorem finiteEtalePresheafStalkPointAction_section
    (P : (FiniteEtaleOver X)ᵒᵖ ⥤ Type u) (α : FiniteEtaleFundamentalGroup η)
    (Y : FiniteEtaleOver X) (p : (finiteEtaleGeometricFiber η).obj Y)
    (s : P.obj (op Y)) :
    finiteEtalePresheafStalkPointAction η P α
      ((finiteEtalePresheafStalkDiagram η P).ιColimitType (op ⟨Y, p⟩) s) =
    (finiteEtalePresheafStalkDiagram η P).ιColimitType (op ⟨Y, α.hom.app Y p⟩) s := rfl

private theorem finiteEtalePresheafStalkPointAction_one
    (P : (FiniteEtaleOver X)ᵒᵖ ⥤ Type u)
    (v : finiteEtalePresheafGeometricStalk η P) :
    finiteEtalePresheafStalkPointAction η P 1 v = v := by
  obtain ⟨j, s, rfl⟩ := (finiteEtalePresheafStalkDiagram η P).ιColimitType_jointly_surjective v
  rfl

private theorem finiteEtalePresheafStalkPointAction_mul
    (P : (FiniteEtaleOver X)ᵒᵖ ⥤ Type u) (α β : FiniteEtaleFundamentalGroup η)
    (v : finiteEtalePresheafGeometricStalk η P) :
    finiteEtalePresheafStalkPointAction η P (α * β) v =
      finiteEtalePresheafStalkPointAction η P α (finiteEtalePresheafStalkPointAction η P β v) := by
  obtain ⟨j, s, rfl⟩ := (finiteEtalePresheafStalkDiagram η P).ιColimitType_jointly_surjective v
  rfl

/-- The original fundamental group acts on the real section colimit. -/
def finiteEtalePresheafGeometricStalkAction
    (P : (FiniteEtaleOver X)ᵒᵖ ⥤ Type u) :
    FiniteEtaleFundamentalGroup η →* Equiv.Perm (finiteEtalePresheafGeometricStalk η P) where
  toFun α := {
    toFun := finiteEtalePresheafStalkPointAction η P α
    invFun := finiteEtalePresheafStalkPointAction η P α⁻¹
    left_inv v := by
      rw [← finiteEtalePresheafStalkPointAction_mul, inv_mul_cancel]
      exact finiteEtalePresheafStalkPointAction_one η P v
    right_inv v := by
      rw [← finiteEtalePresheafStalkPointAction_mul, mul_inv_cancel]
      exact finiteEtalePresheafStalkPointAction_one η P v }
  map_one' := by
    apply Equiv.ext
    intro v
    exact finiteEtalePresheafStalkPointAction_one η P v
  map_mul' α β := by
    apply Equiv.ext
    intro v
    exact finiteEtalePresheafStalkPointAction_mul η P α β v

/-- The action is attached to the coefficient object, without assuming its
stalk is a specified vector space. -/
def finiteEtaleCoefficientSheafGeometricStalkAction
    (M : SheafOfModules.{u} (coefficientRing X K)) :
    FiniteEtaleFundamentalGroup η →*
      Equiv.Perm (finiteEtaleCoefficientSheafGeometricStalk η M) :=
  finiteEtalePresheafGeometricStalkAction η (finiteEtaleCoefficientSheafPresheaf M)

end Ladic
