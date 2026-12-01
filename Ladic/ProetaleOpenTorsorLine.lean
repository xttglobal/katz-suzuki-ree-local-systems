/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleOpenTorsorRestriction
public import Ladic.ProetaleTorsorAssociatedLine
public import Ladic.ModuleSheafLocalIso
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-! The line associated to a geometric torsor commutes with restriction to a
weakly étale scheme. The canonical comparison restricts natural families of
equivariant functions, and is proved invertible on the torsor's own cover. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [WeaklyEtale j]
  (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))

/-- Structural-module restriction along composition with the given weakly
étale map; the coefficient identification is identity on sections. -/
def proetaleStructuralModuleRestriction :
    SheafOfModules.{u + 1} (frameCoefficientRing (largeProetaleStructureRing X)) ⥤
      SheafOfModules.{u + 1} (frameCoefficientRing (largeProetaleStructureRing Y)) :=
  SheafOfModules.pushforward (F := proetaleCompose j)
    (J := ProEt.topology Y) (K := ProEt.topology X)
    (𝟙 (frameCoefficientRing (largeProetaleStructureRing Y)))

local notation "F" => proetaleCompose j
local notation "LX" => proetaleTorsorAssociatedLine X P
local notation "PY" => proetaleTorsorRestriction j P
local notation "LY" => proetaleTorsorAssociatedLine Y PY

/-- Restriction of the equivariant function family. -/
def proetaleTorsorLineRestrictionSection (U : Y.ProEtᵒᵖ)
    (x : (LX).val.obj ((F).op.obj U)) : (LY).val.obj U :=
  ⟨fun V p => x.val ((Over.post F).obj V) p,
    ⟨fun V W f p => x.property.1 _ _ ((Over.post F).map f) p,
      fun V a p => x.property.2 ((Over.post F).obj V) a p⟩⟩

/-- The canonical structural-module morphism; no local inverse or chosen
torsor point enters its definition. -/
def proetaleTorsorLineRestrictionMap :
    (proetaleStructuralModuleRestriction j).obj LX ⟶ LY where
  val := {
    app U := ModuleCat.ofHom
      (X := ((proetaleStructuralModuleRestriction j).obj LX).val.obj U)
      (Y := (LY).val.obj U) {
      toFun := proetaleTorsorLineRestrictionSection j P U
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    naturality {U V} f := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext W p
      change x.val (Over.mk ((F).map W.hom ≫ (F).map f.unop)) p =
        x.val (Over.mk ((F).map (W.hom ≫ f.unop))) p
      exact congrArg
        (fun k : (F).obj W.left ⟶ (F).obj U.unop =>
          (show (largeProetaleStructureRing X).obj.obj (op ((F).obj W.left)) from
            x.val (Over.mk k) p)) ((F).map_comp W.hom f.unop).symm }

/-- The comparison preserves evaluation in every local torsor frame. -/
theorem proetaleTorsorLineRestriction_evaluation (U : Y.ProEt)
    (p : (PY).carrier.obj.obj (op U))
    (x : (LX).val.obj ((F).op.obj (op U))) :
    torsorAssociatedLineEvaluation.{u + 1, u} (largeProetaleStructureRing Y)
      (proetaleStructureUnitsTorsor Y PY) p
      ((proetaleTorsorLineRestrictionMap j P).val.app (op U) x) =
    torsorAssociatedLineEvaluation.{u + 1, u} (largeProetaleStructureRing X)
      (proetaleStructureUnitsTorsor X P) p x := by
  change x.val (Over.mk ((F).map (𝟙 U))) p = x.val (Over.mk (𝟙 ((F).obj U))) p
  exact congrArg
    (fun k : (F).obj U ⟶ (F).obj U =>
      (show (largeProetaleStructureRing X).obj.obj (op ((F).obj U)) from
        x.val (Over.mk k) p)) ((F).map_id U)

/-- At a local torsor point, both sides are the same coefficient line. -/
theorem proetaleTorsorLineRestriction_bijective (U : Y.ProEt)
    (p : (PY).carrier.obj.obj (op U)) :
    Function.Bijective ((proetaleTorsorLineRestrictionMap j P).val.app (op U)) := by
  let eY := torsorAssociatedLineEvaluation.{u + 1, u} (largeProetaleStructureRing Y)
    (proetaleStructureUnitsTorsor Y PY) p
  let eX := torsorAssociatedLineEvaluation.{u + 1, u} (largeProetaleStructureRing X)
    (proetaleStructureUnitsTorsor X P) p
  have h : eY ∘ (proetaleTorsorLineRestrictionMap j P).val.app (op U) = eX := by
    funext x
    exact proetaleTorsorLineRestriction_evaluation j P U p x
  have hb : Function.Bijective
      (eY ∘ (proetaleTorsorLineRestrictionMap j P).val.app (op U)) := h.symm ▸ eX.bijective
  exact hb.of_comp_left eY.injective

/-- The torsor's local-section sieve proves the associated-line comparison
is an isomorphism on the entire smaller site. -/
theorem proetaleTorsorLineRestrictionMap_isIso :
    IsIso (proetaleTorsorLineRestrictionMap j P) := by
  let I := Σ U : Y.ProEt, (PY).carrier.obj.obj (op U)
  let V : I → Y.ProEt := fun i => i.1
  have hV : (ProEt.topology Y).CoversTop V := by
    intro U
    apply (ProEt.topology Y).superset_covering _ ((PY).locally_nonempty U)
    intro W f hf
    obtain ⟨p⟩ := hf
    exact ⟨⟨W, p⟩, ⟨𝟙 W⟩⟩
  apply moduleSheaf_isIso_of_coversTop hV
  intro i W f
  exact proetaleTorsorLineRestriction_bijective j P W ((PY).carrier.obj.map f.op i.2)

/-- Restriction of the associated line is the associated line of the
restricted torsor. -/
def proetaleTorsorLineRestrictionIso :
    (proetaleStructuralModuleRestriction j).obj LX ≅ LY :=
  letI := proetaleTorsorLineRestrictionMap_isIso j P
  asIso (proetaleTorsorLineRestrictionMap j P)

end Ladic
