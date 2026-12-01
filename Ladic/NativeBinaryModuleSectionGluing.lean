/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Glue module sections on two true opens. The overlap equation is the
original restriction equation, and the output is a section of the
original module sheaf over the original scheme. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopCat TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme} (M : X.Modules)

theorem nativeModuleRestriction_comp {U V W : X.Opens}
    (i : W ⟶ V) (j : V ⟶ U) (s : Γ(M, U)) :
    M.presheaf.map i.op (M.presheaf.map j.op s) = M.presheaf.map (i ≫ j).op s := by
  exact (ConcreteCategory.comp_apply _ _ s).symm.trans
    (congrArg (fun f => f s) (M.presheaf.map_comp j.op i.op)).symm

theorem nativeBinaryModuleSection_gluing (U V : X.Opens) (cover : U ⊔ V = ⊤)
    (a : Γ(M, U)) (b : Γ(M, V))
    (hab : M.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a =
      M.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b) :
    ∃ s : Γ(M, ⊤),
      M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s = a ∧
      M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s = b := by
  let C : Bool → X.Opens := fun i => if i then V else U
  let t : ∀ i : Bool, Γ(M, C i) := fun i => by cases i; exact a; exact b
  have hba : M.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op b =
      M.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op a := by
    let q : V ⊓ U ⟶ U ⊓ V := eqToHom (inf_comm V U)
    have h := congrArg (M.presheaf.map q.op) hab.symm
    rw [nativeModuleRestriction_comp, nativeModuleRestriction_comp] at h
    have h₁ : q ≫ homOfLE (inf_le_right : U ⊓ V ≤ V) =
        homOfLE (inf_le_left : V ⊓ U ≤ V) := Subsingleton.elim _ _
    have h₂ : q ≫ homOfLE (inf_le_left : U ⊓ V ≤ U) =
        homOfLE (inf_le_right : V ⊓ U ≤ U) := Subsingleton.elim _ _
    exact (congrArg (fun f : V ⊓ U ⟶ V => M.presheaf.map f.op b) h₁).symm.trans
      (h.trans (congrArg (fun f : V ⊓ U ⟶ U => M.presheaf.map f.op a) h₂))
  have hc : Presheaf.IsCompatible M.presheaf C t := by
    intro i j
    cases i <;> cases j
    · exact congrArg (fun f : U ⊓ U ⟶ U => M.presheaf.map f.op a)
        (Subsingleton.elim _ _)
    · exact hab
    · exact hba
    · exact congrArg (fun f : V ⊓ V ⟶ V => M.presheaf.map f.op b)
        (Subsingleton.elim _ _)
  have hcover : (⊤ : X.Opens) ≤ iSup C := by
    intro x hx
    have hx' : x ∈ U ⊔ V := cover.symm ▸ hx
    rcases Opens.mem_sup.mp hx' with hU | hV
    · exact Opens.mem_iSup.mpr ⟨false, hU⟩
    · exact Opens.mem_iSup.mpr ⟨true, hV⟩
  obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨M.presheaf, Scheme.Modules.isSheaf M⟩ : TopCat.Sheaf Ab X)
    C ⊤ (fun _ => homOfLE le_top) hcover t hc
  exact ⟨s, hs false, hs true⟩

end Ladic
