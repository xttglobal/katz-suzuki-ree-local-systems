/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AbelianTorsorDifference
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! An additive torsor cocycle that is a coboundary supplies a global
torsor point, by correcting and gluing its local sections. -/

@[expose] public noncomputable section
universe u v
namespace Ladic
open CategoryTheory Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : TopCat.{u}} (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v})
  (P : AbelianSheafTorsor F)

theorem additiveTorsor_globalSection_of_coboundary {I : Type*} (U : I → Opens X)
    (hU : iSup U = ⊤) (p : ∀ i, P.carrier.obj.obj (op (U i)))
    (a : ∀ i, F.obj.obj (op (U i)))
    (ha : ∀ i j,
      P.difference
          (P.carrier.obj.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (p i))
          (P.carrier.obj.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (p j)) =
        F.obj.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (a j) -
          F.obj.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (a i)) :
    Nonempty (P.carrier.obj.obj (op (⊤ : Opens X))) := by
  let q i := P.act (-(a i)) (p i)
  have hc : TopCat.Presheaf.IsCompatible P.carrier.obj U q := by
    intro i j
    let li := (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op
    let lj := (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op
    let pi := P.carrier.obj.map li (p i)
    let pj := P.carrier.obj.map lj (p j)
    let ai : F.obj.obj (op (U i ⊓ U j)) := F.obj.map li (a i)
    let aj : F.obj.obj (op (U i ⊓ U j)) := F.obj.map lj (a j)
    have hp : P.act (aj - ai) pi = pj := by
      exact (congrArg (fun c => P.act c pi) (ha i j).symm).trans
        (P.difference_act pi pj)
    have hq : P.act (-aj) pj = P.act (-ai) pi := by
      rw [← hp, ← P.add_act]
      congr 1
      simp only [sub_eq_add_neg, ← add_assoc, neg_add_cancel, zero_add]
    exact (P.act_naturality li (-(a i)) (p i)).trans
      ((congrArg (fun c => P.act c pi) (map_neg (F.obj.map li).hom (a i))).trans
        (hq.symm.trans
          ((congrArg (fun c => P.act c pj) (map_neg (F.obj.map lj).hom (a j)).symm).trans
            (P.act_naturality lj (-(a j)) (p j)).symm)))
  obtain ⟨s, _, _⟩ := TopCat.Sheaf.existsUnique_gluing' P.carrier U ⊤
    (fun i => homOfLE le_top) (by rw [hU]) q hc
  exact ⟨s⟩

end Ladic
