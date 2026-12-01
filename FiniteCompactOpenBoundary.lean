/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FiniteCompactDisjoint
import Ladic.CoefficientOpenNativeUnitRestriction

/-! Comparison of extension by zero under open restriction. The coefficient
unit is identified by restriction of continuous functions. -/
noncomputable section
namespace Katz.FiniteCompact
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
variable {X Y V W : Scheme} (g : W ⟶ V) (j' : W ⟶ X) (j : V ⟶ Y) (f : X ⟶ Y)
    [IsOpenImmersion j'] [IsOpenImmersion j] [IsOpenImmersion f] (h : IsPullback g j' j f)
local notation "S" => fun X => SheafOfModules.unit (largeCoefficientRing X E)
local notation "R" => largeCoefficientOpenRestriction E
local notation "ι" => largeCoefficientOpenRestrictionIsoPullback E f
local notation "N" => (boundaryOnUnit E j).X₁
local notation "b" => boundaryRestrictionIso E g j' j f h (S Y)
local notation "u" => (ι).symm.app (S Y) ≪≫ coefficientOpenUnitRestrictionIso E f
local notation "JR" => R j' ⋙ largeCoefficientOpenExtension E j'

def openBoundaryOnUnitIso : (R f).obj N ≅ (boundaryOnUnit E j').X₁ :=
  (ι).app N ≪≫ b ≪≫ (JR).mapIso u

theorem openBoundaryOnUnitIso_counit :
    (openBoundaryOnUnitIso E g j' j f h).hom ≫ (boundaryOnUnit E j').f =
      (R f).map (boundaryOnUnit E j).f ≫ (coefficientOpenUnitRestrictionIso E f).hom := by
  let adj := largeCoefficientOpenExtensionAdjunction E j'
  let orig := (boundaryOnUnit E j).f
  have nat : (JR).map (u).hom ≫ adj.counit.app (S X) =
    adj.counit.app _ ≫ (u).hom := adj.counit.naturality _
  have counit : (b).hom ≫ adj.counit.app ((largeCoefficientPullback E f).obj (S Y)) =
      (largeCoefficientPullback E f).map orig := boundaryRestriction_counit E g j' j f h (S Y)
  have comp := (ι).hom.naturality orig
  change ((ι).hom.app N ≫ (b).hom ≫ (JR).map (u).hom) ≫ adj.counit.app (S X) = _
  simp only [Category.assoc]
  rw [nat,← Category.assoc (b).hom,counit,← Category.assoc,← comp,Category.assoc]
  change (R f).map orig ≫ (ι).hom.app (S Y) ≫ (ι).inv.app (S Y) ≫ _ = _
  rw [Iso.hom_inv_id_app_assoc]

end Katz.FiniteCompact
