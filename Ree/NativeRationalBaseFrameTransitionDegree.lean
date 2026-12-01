/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.NativeRationalBaseOverlapUnitDegree
import Ladic.NativeGeometricFrameIsoTransition
import Ladic.NativeGeometricLineTensorFrameTransition

/-! Degree of a two-chart frame transition is independent of both chosen
frames. Global line isomorphisms preserve it. The integer is computed by
the Laurent overlap ring isomorphism. -/
noncomputable section
namespace Ree.InfinityChart.RationalBase
open Ladic CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]

def nativeRationalBaseFrameTransitionDegree
    (M : NativeGeometricLine (base (K := K)))
    (p : (moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.obj (op (affine (K := K)).opensRange))
    (q : (moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.obj (op (infinity (K := K)).opensRange)) : ℤ :=
  nativeRationalBaseOverlapUnitDegree
    ((nativeGeometricLineFrameTorsor (base (K := K)) M).difference
      ((moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.map
        (homOfLE (inf_le_right : (affine (K := K)).opensRange ⊓ (infinity (K := K)).opensRange ≤ (infinity (K := K)).opensRange)).op q)
      ((moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.map
        (homOfLE (inf_le_left : (affine (K := K)).opensRange ⊓ (infinity (K := K)).opensRange ≤ (affine (K := K)).opensRange)).op p))

 theorem nativeRationalBaseFrameTransitionDegree_independent
    (M : NativeGeometricLine (base (K := K)))
    (p p' : (moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.obj (op (affine (K := K)).opensRange))
    (q q' : (moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.obj (op (infinity (K := K)).opensRange)) :
    nativeRationalBaseFrameTransitionDegree M p' q' =
      nativeRationalBaseFrameTransitionDegree M p q := by
  let X := base (K := K)
  let P := nativeGeometricLineFrameTorsor X M
  let i : (affine (K := K)).opensRange ⊓ (infinity (K := K)).opensRange ⟶ (affine (K := K)).opensRange := homOfLE inf_le_left
  let j : (affine (K := K)).opensRange ⊓ (infinity (K := K)).opensRange ⟶ (infinity (K := K)).opensRange := homOfLE inf_le_right
  let D := nativeRationalBaseOverlapUnitDegree (K := K)
  let a := P.carrier.obj.map i.op p
  let a' := P.carrier.obj.map i.op p'
  let b := P.carrier.obj.map j.op q
  let b' := P.carrier.obj.map j.op q'
  have ha : D (P.difference a a') = 0 :=
    (congrArg D (P.difference_naturality i.op p p').symm).trans
      (nativeRationalBaseOverlapUnitDegree_affine (P.difference p p'))
  have hb : D (P.difference b' b) = 0 :=
    (congrArg D (P.difference_naturality j.op q' q).symm).trans
      (nativeRationalBaseOverlapUnitDegree_infinity (P.difference q' q))
  change D (P.difference b' a') = D (P.difference b a)
  rw [P.difference_trans b' b a', P.difference_trans b a a',
    map_add, map_add, ha, hb, add_zero, zero_add]

 theorem nativeRationalBaseFrameTransitionDegree_iso
    (M N : NativeGeometricLine (base (K := K))) (e : M.val ≅ N.val)
    (p : (moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.obj (op (affine (K := K)).opensRange))
    (q : (moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.obj (op (infinity (K := K)).opensRange)) :
    nativeRationalBaseFrameTransitionDegree N
      ((moduleLineFrameIsoMap (base (K := K)).sheaf e).hom.app (op (affine (K := K)).opensRange) p)
      ((moduleLineFrameIsoMap (base (K := K)).sheaf e).hom.app (op (infinity (K := K)).opensRange) q) =
      nativeRationalBaseFrameTransitionDegree M p q := by
  let X := base (K := K)
  let P := nativeGeometricLineFrameTorsor X M
  let Q := nativeGeometricLineFrameTorsor X N
  let i : (affine (K := K)).opensRange ⊓ (infinity (K := K)).opensRange ⟶ (affine (K := K)).opensRange := homOfLE inf_le_left
  let j : (affine (K := K)).opensRange ⊓ (infinity (K := K)).opensRange ⟶ (infinity (K := K)).opensRange := homOfLE inf_le_right
  let m := (moduleLineFrameIsoMap X.sheaf e).hom
  have hp := ConcreteCategory.congr_hom (m.naturality i.op) p
  have hq := ConcreteCategory.congr_hom (m.naturality j.op) q
  have h := (congrArg₂ (fun x y => Q.difference x y) hq.symm hp.symm).trans
    (nativeGeometricFrameIsoDifference X M N e ((affine (K := K)).opensRange ⊓ (infinity (K := K)).opensRange) _ _)
  exact congrArg (nativeRationalBaseOverlapUnitDegree (K := K)) h

end Ree.InfinityChart.RationalBase
