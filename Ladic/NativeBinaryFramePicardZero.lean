/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeZariskiGlobalFramePicardZero
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Matching original frame sections on two opens give an original
global frame and hence zero in the Picard group. -/
noncomputable section
namespace Ladic
open CategoryTheory Opposite TopCat TopologicalSpace AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

theorem nativeBinaryTypeSheafSection_gluing {X : TopCat.{u}}
    (F : TopCat.Sheaf (Type u) X) (U V : Opens X) (cover : U ⊔ V = ⊤)
    (a : F.obj.obj (op U)) (b : F.obj.obj (op V))
    (hab : F.obj.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a =
      F.obj.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b) :
    ∃ s : F.obj.obj (op (⊤ : Opens X)),
      F.obj.map (homOfLE (le_top : U ≤ ⊤)).op s = a ∧
      F.obj.map (homOfLE (le_top : V ≤ ⊤)).op s = b := by
  let C : Bool → Opens X := fun i => if i then V else U
  let t : ∀ i : Bool, F.obj.obj (op (C i)) := fun i => by cases i; exact a; exact b
  have hba : F.obj.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op b =
      F.obj.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op a := by
    let q : V ⊓ U ⟶ U ⊓ V := eqToHom (inf_comm V U)
    have h := congrArg (F.obj.map q.op) hab.symm
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply] at h
    exact h
  have hc : Presheaf.IsCompatible F.obj C t := by
    intro i j
    cases i <;> cases j
    · exact congrArg (fun f : U ⊓ U ⟶ U => F.obj.map f.op a)
        (Subsingleton.elim _ _)
    · exact hab
    · exact hba
    · exact congrArg (fun f : V ⊓ V ⟶ V => F.obj.map f.op b)
        (Subsingleton.elim _ _)
  have hcover : (⊤ : Opens X) ≤ iSup C := by
    intro x hx
    have hx' : x ∈ U ⊔ V := cover.symm ▸ hx
    rcases Opens.mem_sup.mp hx' with hU | hV
    · exact Opens.mem_iSup.mpr ⟨false, hU⟩
    · exact Opens.mem_iSup.mpr ⟨true, hV⟩
  obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing'
    F C ⊤ (fun _ => homOfLE le_top) hcover t hc
  exact ⟨s, hs false, hs true⟩

theorem nativeGeometricPicardMk_zero_of_binary_matching_frames
    (X : Scheme.{u}) (M : NativeGeometricLine X)
    (U V : X.Opens) (cover : U ⊔ V = ⊤)
    (p : (moduleLineFrameSheaf X.sheaf M.val).obj.obj (op U))
    (q : (moduleLineFrameSheaf X.sheaf M.val).obj.obj (op V))
    (hpq : (moduleLineFrameSheaf X.sheaf M.val).obj.map
        (homOfLE (inf_le_left : U ⊓ V ≤ U)).op p =
      (moduleLineFrameSheaf X.sheaf M.val).obj.map
        (homOfLE (inf_le_right : U ⊓ V ≤ V)).op q) :
    nativeGeometricPicardMk X M = 0 := by
  obtain ⟨s, _, _⟩ := nativeBinaryTypeSheafSection_gluing
    (moduleLineFrameSheaf X.sheaf M.val) U V cover p q hpq
  exact nativeGeometricPicardMk_zero_of_global_frame X M s

end Ladic
