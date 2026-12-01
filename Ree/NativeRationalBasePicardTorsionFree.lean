/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.NativeRationalBaseUnitFrameTransition
import Ladic.NativeBinaryFrameTransitionPicardZero
import Ladic.NativeGeometricTensorPowerFrameRestriction
import Ladic.NativeLaurentUnitExponent

/-! Torsion vanishing for the Picard group of the original
reciprocal-chart rational base. Every frame, transition and trivialization
is obtained from the line and its tensor power. -/
noncomputable section
namespace Ree.InfinityChart.RationalBase
open Ladic CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]

theorem nativeRationalBasePicardMk_zero_of_constant_transition
    (M : NativeGeometricLine (base (K := K))) (a : K) (ha : a ≠ 0)
    (hr : nativeGeometricLineFrameTransition (base (K := K)) M
      affine.opensRange infinity.opensRange
      (nativeRationalBaseAffineLineFrame M) (nativeRationalBaseInfinityLineFrame M) =
      structuralConstantSection (base (K := K)) (schemeGlobalConstants structureMap)
        (affine.opensRange ⊓ infinity.opensRange) a) :
    nativeGeometricPicardMk (base (K := K)) M = 0 := by
  let X := base (K := K)
  let F := ringUnitsSheaf X.sheaf
  let P := nativeGeometricLineFrameTorsor X M
  let U := (affine (K := K)).opensRange
  let V := (infinity (K := K)).opensRange
  let i : U ⊓ V ⟶ U := homOfLE inf_le_left
  let k := schemeGlobalConstants (structureMap (K := K))
  let aa : (Γ(X, U))ˣ :=
    Units.map (structuralConstantSection X k U).toMonoidHom (Units.mk0 a ha)
  have hA : (F.obj.map i.op (Additive.ofMul aa) : Additive ((Γ(X, U ⊓ V))ˣ)).toMul.val =
      structuralConstantSection X k (U ⊓ V) a := by
    change X.presheaf.map i.op (structuralConstantSection X k U a) = _
    exact structuralConstantSection_res X k i a
  apply nativeGeometricPicardMk_zero_of_binary_transition_extension X M U V
    originalRationalNormCharts_cover (nativeRationalBaseAffineLineFrame M)
    (nativeRationalBaseInfinityLineFrame M) (Additive.ofMul aa)
  change (P.difference
      ((moduleLineFrameSheaf X.sheaf M.val).obj.map (homOfLE inf_le_right).op
        (nativeRationalBaseInfinityLineFrame M))
      ((moduleLineFrameSheaf X.sheaf M.val).obj.map i.op
        (nativeRationalBaseAffineLineFrame M)) : Additive ((Γ(X, U ⊓ V))ˣ)) =
    (F.obj.map i.op (Additive.ofMul aa) : Additive ((Γ(X, U ⊓ V))ˣ))
  apply Additive.ext
  apply Units.ext
  exact hr.trans hA.symm

theorem nativeRationalBaseGeometricLine_torsion_zero
    (M : NativeGeometricLine (base (K := K))) (m : ℕ) (hm : 0 < m)
    (hM : m • nativeGeometricPicardMk (base (K := K)) M = 0) :
    nativeGeometricPicardMk (base (K := K)) M = 0 := by
  let X := base (K := K)
  let U := (affine (K := K)).opensRange
  let V := (infinity (K := K)).opensRange
  let p := nativeRationalBaseAffineLineFrame M
  let q := nativeRationalBaseInfinityLineFrame M
  let P := nativeGeometricLineTensorPower X M m
  obtain ⟨e₀⟩ := (nativeGeometricPicard_torsion_iff X M m).mp hM
  let e : P.val ≅ (nativeGeometricLineUnit X).val := e₀
  let pp := nativeGeometricTensorPowerFrame X M U p m
  let qq := nativeGeometricTensorPowerFrame X M V q m
  obtain ⟨c, hc, ht⟩ := nativeRationalBaseUnitLineFrameTransition_constant
    ((moduleLineFrameIsoMap X.sheaf e).hom.app (op U) pp)
    ((moduleLineFrameIsoMap X.sheaf e).hom.app (op V) qq)
  let r := nativeGeometricLineFrameTransition X M U V p q
  have hpow : r ^ m = structuralConstantSection X
      (schemeGlobalConstants structureMap) (U ⊓ V) c :=
    (nativeGeometricLineFrameTransition_tensorPower X M U V p q m).symm.trans
      ((nativeGeometricLineFrameTransition_iso X P (nativeGeometricLineUnit X)
        e U V pp qq).symm.trans ht)
  let E := (nativeRationalBaseOverlapSectionsIso (K := K)).commRingCatIsoToRingEquiv
  let f := nativeRationalBaseLaurentLineTransitionUnit M
  have hef : E r = f.val := rfl
  have hf : f.val ^ m = LaurentPolynomial.C c := by
    calc
      _ = E (r ^ m) := (congrArg (fun z : LaurentPolynomial K => z ^ m) hef).symm.trans
        (E.map_pow r m).symm
      _ = E (structuralConstantSection X (schemeGlobalConstants structureMap) (U ⊓ V) c) :=
        congrArg E hpow
      _ = LaurentPolynomial.C c := nativeRationalBaseOverlapSectionsIso_constant c
  obtain ⟨a, ha, hfa⟩ := nativeLaurentUnit_constant_of_positive_power_constant
    f.val f.isUnit m hm ⟨c, hc, hf⟩
  have hr : r = structuralConstantSection X (schemeGlobalConstants structureMap) (U ⊓ V) a := by
    apply E.injective
    exact hef.trans (hfa.trans (nativeRationalBaseOverlapSectionsIso_constant a).symm)
  exact nativeRationalBasePicardMk_zero_of_constant_transition M a ha hr

theorem nativeRationalBasePicard_torsion_zero
    (x : NativeGeometricPicard (base (K := K))) (m : ℕ) (hm : 0 < m)
    (hx : m • x = 0) : x = 0 := by
  revert hx
  refine Quotient.inductionOn x (fun M hM => ?_)
  exact nativeRationalBaseGeometricLine_torsion_zero M m hm hM

end Ree.InfinityChart.RationalBase
