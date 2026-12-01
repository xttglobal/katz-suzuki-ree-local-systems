/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeBinaryModuleSectionGluing

/-! Glue the affine unit section and a regular infinity coefficient
using the two slice frames. The only comparison is the explicit overlap
coefficient, so no replacement module action or unspecified chart
compatibility enters the construction. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme} (M : X.Modules)

theorem nativeOverUnitModuleMap_topRestriction (U : X.Opens)
    (φ : SheafOfModules.unit (X.ringCatSheaf.over U) ⟶ M.over U)
    (V : Over U) (r : Γ(X, U)) :
    M.presheaf.map V.hom.op (φ.val.app (op (Over.mk (𝟙 U))) r) =
      φ.val.app (op V) (X.presheaf.map V.hom.op r) := by
  let i : V ⟶ Over.mk (𝟙 U) := Over.homMk V.hom (by simp)
  have h := ConcreteCategory.congr_hom (φ.val.naturality i.op) r
  change φ.val.app (op V) (X.presheaf.map V.hom.op r) =
    M.presheaf.map V.hom.op (φ.val.app (op (Over.mk (𝟙 U))) r) at h
  exact h.symm

theorem nativeOverFrames_binarySection (A B : X.Opens) (cover : A ⊔ B = ⊤)
    (eA : M.over A ≅ SheafOfModules.unit (X.ringCatSheaf.over A))
    (eB : M.over B ≅ SheafOfModules.unit (X.ringCatSheaf.over B))
    (t : Γ(X, B))
    (hc : eB.hom.val.app (op (Over.mk (homOfLE (inf_le_right : A ⊓ B ≤ B))))
      (eA.inv.val.app (op (Over.mk (homOfLE (inf_le_left : A ⊓ B ≤ A))))
        (1 : Γ(X, A ⊓ B))) =
      X.presheaf.map (homOfLE (inf_le_right : A ⊓ B ≤ B)).op t) :
    ∃ s : Γ(M, ⊤),
      M.presheaf.map (homOfLE (le_top : A ≤ ⊤)).op s =
        eA.inv.val.app (op (Over.mk (𝟙 A))) (1 : Γ(X, A)) ∧
      M.presheaf.map (homOfLE (le_top : B ≤ ⊤)).op s =
        eB.inv.val.app (op (Over.mk (𝟙 B))) t := by
  let VA : Over A := Over.mk (homOfLE (inf_le_left : A ⊓ B ≤ A))
  let VB : Over B := Over.mk (homOfLE (inf_le_right : A ⊓ B ≤ B))
  have hA := nativeOverUnitModuleMap_topRestriction M A eA.inv VA (1 : Γ(X, A))
  have hB := nativeOverUnitModuleMap_topRestriction M B eB.inv VB t
  change M.presheaf.map (homOfLE (inf_le_left : A ⊓ B ≤ A)).op
      (eA.inv.val.app (op (Over.mk (𝟙 A))) (1 : Γ(X, A))) =
    eA.inv.val.app (op VA)
      (X.presheaf.map (homOfLE (inf_le_left : A ⊓ B ≤ A)).op (1 : Γ(X, A))) at hA
  change M.presheaf.map (homOfLE (inf_le_right : A ⊓ B ≤ B)).op
      (eB.inv.val.app (op (Over.mk (𝟙 B))) t) =
    eB.inv.val.app (op VB)
      (X.presheaf.map (homOfLE (inf_le_right : A ⊓ B ≤ B)).op t) at hB
  have hinj : Function.Injective (eB.hom.val.app (op VB)) := by
    intro a b hab
    have ha := congrArg
      (fun f : M.over B ⟶ M.over B => f.val.app (op VB) a) eB.hom_inv_id
    have hb := congrArg
      (fun f : M.over B ⟶ M.over B => f.val.app (op VB) b) eB.hom_inv_id
    change eB.inv.val.app (op VB) (eB.hom.val.app (op VB) a) = a at ha
    change eB.inv.val.app (op VB) (eB.hom.val.app (op VB) b) = b at hb
    exact ha.symm.trans ((congrArg (eB.inv.val.app (op VB)) hab).trans hb)
  apply nativeBinaryModuleSection_gluing M A B cover
  apply hinj
  rw [hA, hB, map_one]
  have ht := congrArg
    (fun f : SheafOfModules.unit (X.ringCatSheaf.over B) ⟶
      SheafOfModules.unit (X.ringCatSheaf.over B) =>
        f.val.app (op VB) (X.presheaf.map VB.hom.op t)) eB.inv_hom_id
  change eB.hom.val.app (op VB)
    (eB.inv.val.app (op VB) (X.presheaf.map VB.hom.op t)) =
      X.presheaf.map VB.hom.op t at ht
  exact hc.trans ht.symm

end Ladic
