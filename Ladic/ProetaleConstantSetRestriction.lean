/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleDiscreteSet
public import Ladic.ProetaleSetRestriction

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Continuous sections restrict to the same continuous-section sheaf on
the covering scheme. -/
noncomputable def proetaleContinuousSetRestrictionIso {X Y : Scheme.{u}}
    (f : X ⟶ Y) [WeaklyEtale f] (A : Type (u + 1)) [TopologicalSpace A] :
    (proetaleSetRestriction f).obj (proetaleContinuousSet Y A) ≅
      proetaleContinuousSet X A := Iso.refl _

/-- Restriction preserves the constant sheaf associated to any set. -/
noncomputable def proetaleConstantSetRestrictionIso {X Y : Scheme.{u}}
    (f : X ⟶ Y) [WeaklyEtale f] (A : Type (u + 1)) :
    (proetaleSetRestriction f).obj
      ((constantSheaf (ProEt.topology Y) (Type (u + 1))).obj A) ≅
        (constantSheaf (ProEt.topology X) (Type (u + 1))).obj A := by
  letI : TopologicalSpace A := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  exact (proetaleSetRestriction f).mapIso (proetaleDiscreteSetConstantIso Y A) ≪≫
    proetaleContinuousSetRestrictionIso f A ≪≫ (proetaleDiscreteSetConstantIso X A).symm

/-- A constant sheaf stays constant after restriction along a weakly étale map. -/
theorem proetaleSetRestriction_isConstant {X Y : Scheme.{u}}
    (f : X ⟶ Y) [WeaklyEtale f] (T : Sheaf (ProEt.topology Y) (Type (u + 1)))
    (hT : Sheaf.IsConstant (ProEt.topology Y) T) :
    Sheaf.IsConstant (ProEt.topology X) ((proetaleSetRestriction f).obj T) := by
  obtain ⟨A, ⟨e⟩⟩ := hT.mem_essImage
  exact Sheaf.isConstant_of_iso _
    ((proetaleSetRestriction f).mapIso e.symm ≪≫ proetaleConstantSetRestrictionIso f A)

end Ladic
