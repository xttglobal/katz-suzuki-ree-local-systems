/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AdditiveTorsorZariskiGluing

/-! Differences of local torsor sections give the ordinary additive Čech
cocycle, on Zariski intersections and all their refinements. -/

@[expose] public noncomputable section
universe u v
namespace Ladic
open CategoryTheory Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : TopCat.{u}} {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v}}
  (P : AbelianSheafTorsor F) {I : Type*} (U : I → Opens X)
  (p : ∀ i, P.carrier.obj.obj (op (U i)))

def additiveTorsorCechDifference (i j : I) : F.obj.obj (op (U i ⊓ U j)) :=
  P.difference
    (P.carrier.obj.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (p i))
    (P.carrier.obj.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (p j))

theorem additiveTorsorCechDifference_restrict (i j : I) (V : Opens X)
    (hi : V ≤ U i) (hj : V ≤ U j) :
    F.obj.map (homOfLE (le_inf hi hj)).op (additiveTorsorCechDifference P U p i j) =
      P.difference (P.carrier.obj.map (homOfLE hi).op (p i))
        (P.carrier.obj.map (homOfLE hj).op (p j)) := by
  have h := P.difference_naturality (homOfLE (le_inf hi hj)).op
    (P.carrier.obj.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (p i))
    (P.carrier.obj.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (p j))
  have hl : P.carrier.obj.map (homOfLE (le_inf hi hj)).op
      (P.carrier.obj.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (p i)) =
      P.carrier.obj.map (homOfLE hi).op (p i) := by
    rw [← Functor.map_comp_apply, ← op_comp]
    rfl
  have hr : P.carrier.obj.map (homOfLE (le_inf hi hj)).op
      (P.carrier.obj.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (p j)) =
      P.carrier.obj.map (homOfLE hj).op (p j) := by
    rw [← Functor.map_comp_apply, ← op_comp]
    rfl
  exact h.trans (congrArg₂ P.difference hl hr)

theorem additiveTorsorCechDifference_cocycle (i j k : I) (V : Opens X)
    (hi : V ≤ U i) (hj : V ≤ U j) (hk : V ≤ U k) :
    F.obj.map (homOfLE (le_inf hi hj)).op (additiveTorsorCechDifference P U p i j) +
      F.obj.map (homOfLE (le_inf hj hk)).op (additiveTorsorCechDifference P U p j k) =
      F.obj.map (homOfLE (le_inf hi hk)).op (additiveTorsorCechDifference P U p i k) := by
  rw [additiveTorsorCechDifference_restrict P U p i j V hi hj,
    additiveTorsorCechDifference_restrict P U p j k V hj hk,
    additiveTorsorCechDifference_restrict P U p i k V hi hk]
  exact (P.difference_trans _ _ _).symm

end Ladic
