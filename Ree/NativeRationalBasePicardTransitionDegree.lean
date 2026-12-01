/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.NativeRationalBaseFrameTransitionDegree
import Ree.NativeRationalBasePicardTorsionFree
import Ladic.NativeGeometricPicard

/-! An integer homomorphism on the Picard quotient of the original
rational base. It is the Laurent exponent of chart frame transitions; no
cohomological dimension, chosen degree function or replacement Picard
group is used. -/
noncomputable section
namespace Ree.InfinityChart.RationalBase
open Ladic CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]

 def nativeRationalBaseLineTransitionDegree
    (M : NativeGeometricLine (base (K := K))) : ℤ :=
  nativeRationalBaseFrameTransitionDegree M
    (nativeRationalBaseAffineLineFrame M) (nativeRationalBaseInfinityLineFrame M)

 theorem nativeRationalBaseLineTransitionDegree_iso
    (M N : NativeGeometricLine (base (K := K))) (e : M.val ≅ N.val) :
    nativeRationalBaseLineTransitionDegree M = nativeRationalBaseLineTransitionDegree N :=
  (nativeRationalBaseFrameTransitionDegree_iso M N e
    (nativeRationalBaseAffineLineFrame M) (nativeRationalBaseInfinityLineFrame M)).symm.trans
      (nativeRationalBaseFrameTransitionDegree_independent N
        (nativeRationalBaseAffineLineFrame N)
        ((moduleLineFrameIsoMap (base (K := K)).sheaf e).hom.app (op affine.opensRange)
          (nativeRationalBaseAffineLineFrame M))
        (nativeRationalBaseInfinityLineFrame N)
        ((moduleLineFrameIsoMap (base (K := K)).sheaf e).hom.app (op infinity.opensRange)
          (nativeRationalBaseInfinityLineFrame M)))

 theorem nativeRationalBaseFrameTransitionDegree_tensor
    (M N : NativeGeometricLine (base (K := K)))
    (p : (moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.obj (op affine.opensRange))
    (q : (moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.obj (op infinity.opensRange))
    (a : (moduleLineFrameSheaf (base (K := K)).sheaf N.val).obj.obj (op affine.opensRange))
    (b : (moduleLineFrameSheaf (base (K := K)).sheaf N.val).obj.obj (op infinity.opensRange)) :
    nativeRationalBaseFrameTransitionDegree (nativeGeometricLineTensor (base (K := K)) M N)
      (moduleTensorLineFrame (base (K := K)).sheaf M.val N.val affine.opensRange p a)
      (moduleTensorLineFrame (base (K := K)).sheaf M.val N.val infinity.opensRange q b) =
      nativeRationalBaseFrameTransitionDegree M p q + nativeRationalBaseFrameTransitionDegree N a b := by
  let X := base (K := K)
  let U := (affine (K := K)).opensRange
  let V := (infinity (K := K)).opensRange
  let D := nativeRationalBaseOverlapUnitDegree (K := K)
  let transition (L : NativeGeometricLine X)
      (x : (moduleLineFrameSheaf X.sheaf L.val).obj.obj (op U))
      (y : (moduleLineFrameSheaf X.sheaf L.val).obj.obj (op V)) :
      Additive ((Γ(X, U ⊓ V))ˣ) :=
    (nativeGeometricLineFrameTorsor X L).difference
      ((moduleLineFrameSheaf X.sheaf L.val).obj.map (homOfLE inf_le_right).op y)
      ((moduleLineFrameSheaf X.sheaf L.val).obj.map (homOfLE inf_le_left).op x)
  let pp := moduleTensorLineFrame X.sheaf M.val N.val U p a
  let qq := moduleTensorLineFrame X.sheaf M.val N.val V q b
  have ht : transition (nativeGeometricLineTensor X M N) pp qq =
      transition M p q + transition N a b := by
    apply Additive.ext
    apply Units.ext
    exact nativeGeometricLineFrameTransition_tensor X M N U V p q a b
  change D (transition (nativeGeometricLineTensor X M N) pp qq) =
    D (transition M p q) + D (transition N a b)
  exact (congrArg D ht).trans (D.map_add _ _)

 theorem nativeRationalBaseLineTransitionDegree_tensor
    (M N : NativeGeometricLine (base (K := K))) :
    nativeRationalBaseLineTransitionDegree (nativeGeometricLineTensor (base (K := K)) M N) =
      nativeRationalBaseLineTransitionDegree M + nativeRationalBaseLineTransitionDegree N := by
  let T := nativeGeometricLineTensor (base (K := K)) M N
  let p := moduleTensorLineFrame (base (K := K)).sheaf M.val N.val affine.opensRange
    (nativeRationalBaseAffineLineFrame M) (nativeRationalBaseAffineLineFrame N)
  let q := moduleTensorLineFrame (base (K := K)).sheaf M.val N.val infinity.opensRange
    (nativeRationalBaseInfinityLineFrame M) (nativeRationalBaseInfinityLineFrame N)
  exact (nativeRationalBaseFrameTransitionDegree_independent T p
    (nativeRationalBaseAffineLineFrame T) q (nativeRationalBaseInfinityLineFrame T)).trans
      (nativeRationalBaseFrameTransitionDegree_tensor M N _ _ _ _)

 theorem nativeRationalBaseLineTransitionDegree_unit :
    nativeRationalBaseLineTransitionDegree (nativeGeometricLineUnit (base (K := K))) = 0 := by
  obtain ⟨a, ha, h⟩ := nativeRationalBaseUnitLineFrameTransition_constant
    (nativeRationalBaseAffineLineFrame (nativeGeometricLineUnit (base (K := K))))
    (nativeRationalBaseInfinityLineFrame (nativeGeometricLineUnit (base (K := K))))
  exact nativeRationalBaseOverlapUnitDegree_constant _ a ha h

 def nativeRationalBasePicardTransitionDegree : NativeGeometricPicard (base (K := K)) →+ ℤ where
  toFun := Quotient.lift nativeRationalBaseLineTransitionDegree
    (fun M N h => nativeRationalBaseLineTransitionDegree_iso M N h.some)
  map_zero' := nativeRationalBaseLineTransitionDegree_unit
  map_add' x y := by
    refine Quotient.inductionOn₂ x y (fun M N => ?_)
    exact nativeRationalBaseLineTransitionDegree_tensor M N

 theorem nativeRationalBasePicardTransitionDegree_mk
    (M : NativeGeometricLine (base (K := K))) :
    nativeRationalBasePicardTransitionDegree (nativeGeometricPicardMk (base (K := K)) M) =
      nativeLaurentUnitExponent (nativeRationalBaseLaurentLineTransitionUnit M) := rfl

 theorem nativeRationalBasePicardTransitionDegree_eq_zero_iff
    (x : NativeGeometricPicard (base (K := K))) :
    nativeRationalBasePicardTransitionDegree x = 0 ↔ x = 0 := by
  constructor
  · revert x
    intro x
    refine Quotient.inductionOn x (fun M => ?_)
    intro hx
    let f := nativeRationalBaseLaurentLineTransitionUnit M
    have he : nativeLaurentUnitExponent f = 0 := hx
    obtain ⟨a, ha, hf⟩ := nativeLaurentUnitExponent_spec f
    have hf' : f.val = LaurentPolynomial.C a := by
      rw [he, LaurentPolynomial.T_zero, mul_one] at hf
      exact hf
    let E := (nativeRationalBaseOverlapSectionsIso (K := K)).commRingCatIsoToRingEquiv
    have hr : nativeGeometricLineFrameTransition (base (K := K)) M
        affine.opensRange infinity.opensRange (nativeRationalBaseAffineLineFrame M)
        (nativeRationalBaseInfinityLineFrame M) =
      structuralConstantSection (base (K := K)) (schemeGlobalConstants structureMap)
        (affine.opensRange ⊓ infinity.opensRange) a := by
      apply E.injective
      exact hf'.trans (nativeRationalBaseOverlapSectionsIso_constant a).symm
    exact nativeRationalBasePicardMk_zero_of_constant_transition M a ha hr
  · rintro rfl
    exact map_zero _

 theorem nativeRationalBasePicardTransitionDegree_injective :
    Function.Injective (nativeRationalBasePicardTransitionDegree (K := K)) := by
  intro x y h
  apply sub_eq_zero.mp
  apply (nativeRationalBasePicardTransitionDegree_eq_zero_iff (x - y)).mp
  rw [map_sub, h, sub_self]

end Ree.InfinityChart.RationalBase
