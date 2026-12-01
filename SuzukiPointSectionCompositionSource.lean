/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiPointedOpenAction
import SuzukiCoefficientPullbackCoherence
import Ladic.CoefficientGlobalSectionsComposition

/-! Pulling a section through a coefficient adjunction agrees with
iterated pullback. -/
noncomputable section
namespace Suzuki.PointCoherence
open CategoryTheory CategoryTheory.Functor AlgebraicGeometry Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000
set_option maxRecDepth 2300
variable (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
variable {X Y Z : Scheme.{0}}
local notation "Γc" => largeCoefficientGlobalSections E
local notation "P" => largeCoefficientPullback E
local notation "D" => largeCoefficientPushforward E
local notation "A" => largeCoefficientPullbackAdjunction E
local notation "C" => largeCoefficientPushforwardGlobalSectionsIso E

def pullSections (f : X ⟶ Y) : Γc Y ⟶ P f ⋙ Γc X where
  app M := (Γc Y).map ((A f).unit.app M) ≫ (C f).hom.app ((P f).obj M)
  naturality {M N} u := by
    have h := (A f).unit.naturality u
    change u ≫ (A f).unit.app N = (A f).unit.app M ≫ (D f).map ((P f).map u) at h
    rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg ((Γc Y).map ((A f).unit.app M) ≫ ·) ((C f).hom.naturality ((P f).map u))

theorem pullSections_comp (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (hk : f ≫ g = k)
    (M : SheafOfModules.{1} (largeCoefficientRing Z E)) :
    (pullSections E g).app M ≫ (pullSections E f).app ((P g).obj M) ≫
      (Γc X).map ((pullComp E f g k hk).hom.app M) = (pullSections E k).app M := by
  subst k
  let M₁ := (P g).obj M
  let M₂ := (P f).obj M₁
  let M₃ := (P (f ≫ g)).obj M
  let t : M₂ ⟶ M₃ := (largeCoefficientPullbackCompIso E f g).hom.app M
  let j := (largeCoefficientPushforwardCompIso E f g).hom
  let u := (A f).unit.app M₁
  have hu := largeCoefficientPullbackAdjunction_unit_comp E f g M
  change (A g).unit.app M ≫ (D g).map u ≫ j.app M₂ ≫ (D (f ≫ g)).map t = _ at hu
  have hcomp := largeCoefficientPushforwardGlobalSectionsIso_comp E f g M₂
  change (Γc Z).map (j.app M₂) ≫ (C (f ≫ g)).hom.app M₂ =
    (C g).hom.app ((D f).obj M₂) ≫ (C f).hom.app M₂ at hcomp
  change ((Γc Z).map ((A g).unit.app M) ≫ (C g).hom.app M₁) ≫
    ((Γc Y).map u ≫ (C f).hom.app M₂) ≫ (Γc X).map t =
    (Γc Z).map ((A (f ≫ g)).unit.app M) ≫ (C (f ≫ g)).hom.app M₃
  rw [← hu]
  simp only [Functor.map_comp, Category.assoc]
  rw [show (Γc Z).map ((D (f ≫ g)).map t) ≫ (C (f ≫ g)).hom.app M₃ =
    (C (f ≫ g)).hom.app M₂ ≫ (Γc X).map t from (C (f ≫ g)).hom.naturality t]
  rw [reassoc_of% hcomp]
  rw [show (Γc Z).map ((D g).map u) ≫ (C g).hom.app ((D f).obj M₂) ≫ _ =
    (C g).hom.app M₁ ≫ (Γc Y).map u ≫ _ from (C g).hom.naturality_assoc u _]

theorem pointAction_app {S T : Scheme.{0}} (b : S ⟶ T) (u : S ⟶ S) (h : u ≫ b = b)
    (M : SheafOfModules.{1} (largeCoefficientRing T E)) :
    (pointSectionsAction E b u h).app M = (pullSections E u).app ((P b).obj M) ≫
      (Γc S).map ((pullComp E u b b h).hom.app M) := by
  let m := (pullComp E u b b h).hom.app M
  change (Γc S).map ((A u).unit.app ((P b).obj M) ≫ (D u).map m) ≫
    (C u).hom.app _ = ((Γc S).map ((A u).unit.app ((P b).obj M)) ≫ (C u).hom.app _) ≫ (Γc S).map m
  rw [Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg ((Γc S).map ((A u).unit.app ((P b).obj M)) ≫ ·) ((C u).hom.naturality m)

end Suzuki.PointCoherence
