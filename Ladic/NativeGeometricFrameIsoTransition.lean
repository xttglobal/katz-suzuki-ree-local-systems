/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricFrameIsoDifference
import Ladic.NativeUnitLineFrameCoefficient

/-! The line-isomorphism frame map preserves the transition.
Structural-line frame coefficients also commute with restriction. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

theorem nativeUnitLineFrameCoefficient_restrict (X : Scheme.{u})
    {U V : X.Opens} (f : V ⟶ U)
    (p : (moduleLineFrameSheaf X.sheaf (nativeGeometricLineUnit X).val).obj.obj (op U)) :
    nativeUnitLineFrameCoefficient X V
      ((moduleLineFrameSheaf X.sheaf (nativeGeometricLineUnit X).val).obj.map f.op p) =
    X.presheaf.map f.op (nativeUnitLineFrameCoefficient X U p) := rfl

theorem nativeGeometricLineFrameTransition_iso (X : Scheme.{u})
    (M N : NativeGeometricLine X) (e : M.val ≅ N.val) (A B : X.Opens)
    (p : (moduleLineFrameSheaf X.sheaf M.val).obj.obj (op A))
    (q : (moduleLineFrameSheaf X.sheaf M.val).obj.obj (op B)) :
    nativeGeometricLineFrameTransition X N A B
      ((moduleLineFrameIsoMap X.sheaf e).hom.app (op A) p)
      ((moduleLineFrameIsoMap X.sheaf e).hom.app (op B) q) =
    nativeGeometricLineFrameTransition X M A B p q := by
  let i : A ⊓ B ⟶ A := homOfLE inf_le_left
  let j : A ⊓ B ⟶ B := homOfLE inf_le_right
  let m := (moduleLineFrameIsoMap X.sheaf e).hom
  let P := nativeGeometricLineFrameTorsor X M
  let Q := nativeGeometricLineFrameTorsor X N
  have hp := ConcreteCategory.congr_hom (m.naturality i.op) p
  have hq := ConcreteCategory.congr_hom (m.naturality j.op) q
  have h : Q.difference
      ((moduleLineFrameSheaf X.sheaf N.val).obj.map j.op (m.app (op B) q))
      ((moduleLineFrameSheaf X.sheaf N.val).obj.map i.op (m.app (op A) p)) =
    P.difference
      ((moduleLineFrameSheaf X.sheaf M.val).obj.map j.op q)
      ((moduleLineFrameSheaf X.sheaf M.val).obj.map i.op p) :=
    (congrArg₂ (fun x y => Q.difference x y) hq.symm hp.symm).trans
      (nativeGeometricFrameIsoDifference X M N e (A ⊓ B) _ _)
  unfold nativeGeometricLineFrameTransition
  exact congrArg (fun d : Additive ((Γ(X, A ⊓ B))ˣ) => d.toMul.val) h

end Ladic
