/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryReciprocalBaseProper
import Ladic.BinaryOpenGluingIntersection
import Ladic.NativePolynomialOpenChartLineFrames
import Ladic.NativePolynomialChartUnitConstants
import Ladic.NativeLaurentUnitExponent
import Ladic.NativeGeometricLineFrameClass
import Ladic.NativeGeometricFrameIsoTransition
import Ladic.NativeGeometricLineTensorFrameTransition
import Ladic.NativeBinaryFrameTransitionPicardZero
import Ladic.NativeBinaryOpenUnitClutchingFrameTransition
import Ladic.OpenAffineChartSections
import Ladic.OpenAffineChartConstants

/-! The all-field reciprocal base used by the original Airy cover has
geometric Picard group Z. Both polynomial open charts supply frames
through PID affine algebraization. Their Laurent overlap supplies an
intrinsic frame-independent exponent. Its kernel is trivial by
matching-frame gluing; each integer is realized by the monomial clutching
line. -/
noncomputable section
namespace Suzuki.OriginalAiryReciprocalBase
open Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K]

theorem nativeReciprocalCharts_cover :
    (affine (K := K)).opensRange ⊔ infinity.opensRange = ⊤ := by
  ext z
  change ((∃ x, affine x = z) ∨ (∃ y, infinity y = z)) ↔ True
  exact ⟨fun _ => trivial, fun _ => covered z⟩

theorem nativeReciprocalOverlap_range :
    (negative (K := K) ≫ affine).opensRange = affine.opensRange ⊓ infinity.opensRange := by
  ext z
  change (∃ w, (negative ≫ affine) w = z) ↔
    (∃ x, affine x = z) ∧ (∃ y, infinity y = z)
  exact binaryOpenGluing_overlap_range negative positive z

def nativeReciprocalBaseAffineLineFrame (M : NativeGeometricLine (base (K := K))) :
    (moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.obj (op affine.opensRange) :=
  Classical.choice (nativePolynomialOpenChartGeometricLine_has_frame K affine M)

def nativeReciprocalBaseInfinityLineFrame (M : NativeGeometricLine (base (K := K))) :
    (moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.obj (op infinity.opensRange) :=
  Classical.choice (nativePolynomialOpenChartGeometricLine_has_frame K infinity M)

theorem nativeReciprocalBaseAffineUnit_is_base_constant
    (f : Γ(base (K := K), affine.opensRange)) (hf : IsUnit f) :
    ∃ a : K, a ≠ 0 ∧ f = structuralConstantSection (base (K := K))
      (schemeGlobalConstants structureMap) affine.opensRange a :=
  nativePolynomialChartUnit_is_base_constant K affine structureMap affine_structure f hf

theorem nativeReciprocalBaseInfinityUnit_is_base_constant
    (f : Γ(base (K := K), infinity.opensRange)) (hf : IsUnit f) :
    ∃ a : K, a ≠ 0 ∧ f = structuralConstantSection (base (K := K))
      (schemeGlobalConstants structureMap) infinity.opensRange a :=
  nativePolynomialChartUnit_is_base_constant K infinity structureMap infinity_structure f hf

def nativeReciprocalBaseOverlapSectionsIso :
    Γ(base (K := K), affine.opensRange ⊓ infinity.opensRange) ≅
      CommRingCat.of (LaurentPolynomial K) :=
  (base (K := K)).presheaf.mapIso
    (eqToIso (nativeReciprocalOverlap_range (K := K))).op ≪≫
      openAffineChartSectionsIso (negative (K := K) ≫ affine)

def nativeReciprocalBaseLineTransitionUnit (M : NativeGeometricLine (base (K := K))) :
    (Γ(base (K := K), affine.opensRange ⊓ infinity.opensRange))ˣ :=
  ((nativeGeometricLineFrameTorsor (base (K := K)) M).difference
    ((moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.map
      (homOfLE (inf_le_right : affine.opensRange ⊓ infinity.opensRange ≤ infinity.opensRange)).op
      (nativeReciprocalBaseInfinityLineFrame M))
    ((moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.map
      (homOfLE (inf_le_left : affine.opensRange ⊓ infinity.opensRange ≤ affine.opensRange)).op
      (nativeReciprocalBaseAffineLineFrame M)) :
    Additive ((Γ(base (K := K), affine.opensRange ⊓ infinity.opensRange))ˣ)).toMul

def nativeReciprocalBaseLaurentLineTransitionUnit
    (M : NativeGeometricLine (base (K := K))) : (LaurentPolynomial K)ˣ :=
  Units.map (nativeReciprocalBaseOverlapSectionsIso (K := K)).commRingCatIsoToRingEquiv.toMonoidHom
    (nativeReciprocalBaseLineTransitionUnit M)

theorem nativeReciprocalBaseLaurentLineTransition_monomial
    (M : NativeGeometricLine (base (K := K))) :
    ∃ a : K, a ≠ 0 ∧ ∃ n : ℤ,
      (nativeReciprocalBaseLaurentLineTransitionUnit M).val =
        LaurentPolynomial.C a * LaurentPolynomial.T n :=
  nativeLaurentUnit_exists_monomial _ (nativeReciprocalBaseLaurentLineTransitionUnit M).isUnit

theorem nativeReciprocalBaseOverlap_structure :
    (negative (K := K) ≫ affine) ≫ structureMap =
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : K →+* LaurentPolynomial K)) := by
  rw [Category.assoc, affine_structure]
  change Spec.map (CommRingCat.ofHom (oppositeCoordinate (K := K))) ≫
    Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) = _
  rw [← Spec.map_comp]
  congr 1
  ext a
  simp [oppositeCoordinate]

theorem nativeReciprocalBaseOverlapSectionsIso_constant (a : K) :
    (nativeReciprocalBaseOverlapSectionsIso (K := K)).hom
      (structuralConstantSection (base (K := K)) (schemeGlobalConstants structureMap)
        (affine.opensRange ⊓ infinity.opensRange) a) = LaurentPolynomial.C a := by
  let j := negative (K := K) ≫ affine
  let h := nativeReciprocalOverlap_range (K := K)
  have ht : (base (K := K)).presheaf.map (eqToIso h).op.hom
      (structuralConstantSection (base (K := K)) (schemeGlobalConstants structureMap)
        (affine.opensRange ⊓ infinity.opensRange) a) =
    structuralConstantSection (base (K := K)) (schemeGlobalConstants structureMap)
      j.opensRange a :=
    structuralConstantSection_res (base (K := K)) (schemeGlobalConstants structureMap)
      (eqToIso h).op.hom.unop a
  change (openAffineChartSectionsIso j).hom
    ((base (K := K)).presheaf.map (eqToIso h).op.hom
      (structuralConstantSection (base (K := K)) (schemeGlobalConstants structureMap)
        (affine.opensRange ⊓ infinity.opensRange) a)) = _
  rw [ht]
  exact openAffineChartSectionsIso_constant j structureMap
    (CommRingCat.ofHom (LaurentPolynomial.C : K →+* LaurentPolynomial K))
    nativeReciprocalBaseOverlap_structure a

def nativeReciprocalBaseOverlapUnitDegree :
    Additive ((Γ(base (K := K), affine.opensRange ⊓ infinity.opensRange))ˣ) →+ ℤ :=
  nativeLaurentUnitExponentHom.comp
    (Units.map (nativeReciprocalBaseOverlapSectionsIso (K := K)).commRingCatIsoToRingEquiv.toMonoidHom).toAdditive

 theorem nativeReciprocalBaseOverlapUnitDegree_constant
    (u : Additive ((Γ(base (K := K), affine.opensRange ⊓ infinity.opensRange))ˣ))
    (a : K) (ha : a ≠ 0)
    (hu : u.toMul.val = structuralConstantSection (base (K := K))
      (schemeGlobalConstants structureMap) (affine.opensRange ⊓ infinity.opensRange) a) :
    nativeReciprocalBaseOverlapUnitDegree u = 0 := by
  apply nativeLaurentUnitExponent_eq _ ha
  change (nativeReciprocalBaseOverlapSectionsIso (K := K)).hom u.toMul.val =
    LaurentPolynomial.C a * LaurentPolynomial.T 0
  rw [hu, nativeReciprocalBaseOverlapSectionsIso_constant,
    LaurentPolynomial.T_zero, mul_one]

 theorem nativeReciprocalBaseOverlapUnitDegree_affine
    (u : (ringUnitsSheaf (base (K := K)).sheaf).obj.obj (op affine.opensRange)) :
    nativeReciprocalBaseOverlapUnitDegree
      ((ringUnitsSheaf (base (K := K)).sheaf).obj.map
        (homOfLE (inf_le_left : affine.opensRange ⊓ infinity.opensRange ≤ affine.opensRange)).op u) = 0 := by
  obtain ⟨a, ha, hu⟩ := nativeReciprocalBaseAffineUnit_is_base_constant u.toMul.val u.toMul.isUnit
  apply nativeReciprocalBaseOverlapUnitDegree_constant _ a ha
  change (base (K := K)).presheaf.map
    (homOfLE (inf_le_left : affine.opensRange ⊓ infinity.opensRange ≤ affine.opensRange)).op u.toMul.val = _
  exact (congrArg ((base (K := K)).presheaf.map _) hu).trans
    (structuralConstantSection_res (base (K := K)) (schemeGlobalConstants structureMap)
      (homOfLE inf_le_left) a)

 theorem nativeReciprocalBaseOverlapUnitDegree_infinity
    (u : (ringUnitsSheaf (base (K := K)).sheaf).obj.obj (op infinity.opensRange)) :
    nativeReciprocalBaseOverlapUnitDegree
      ((ringUnitsSheaf (base (K := K)).sheaf).obj.map
        (homOfLE (inf_le_right : affine.opensRange ⊓ infinity.opensRange ≤ infinity.opensRange)).op u) = 0 := by
  obtain ⟨a, ha, hu⟩ := nativeReciprocalBaseInfinityUnit_is_base_constant u.toMul.val u.toMul.isUnit
  apply nativeReciprocalBaseOverlapUnitDegree_constant _ a ha
  change (base (K := K)).presheaf.map
    (homOfLE (inf_le_right : affine.opensRange ⊓ infinity.opensRange ≤ infinity.opensRange)).op u.toMul.val = _
  exact (congrArg ((base (K := K)).presheaf.map _) hu).trans
    (structuralConstantSection_res (base (K := K)) (schemeGlobalConstants structureMap)
      (homOfLE inf_le_right) a)

def nativeReciprocalBaseFrameTransitionDegree
    (M : NativeGeometricLine (base (K := K)))
    (p : (moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.obj (op (affine (K := K)).opensRange))
    (q : (moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.obj (op (infinity (K := K)).opensRange)) : ℤ :=
  nativeReciprocalBaseOverlapUnitDegree
    ((nativeGeometricLineFrameTorsor (base (K := K)) M).difference
      ((moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.map
        (homOfLE (inf_le_right : (affine (K := K)).opensRange ⊓ (infinity (K := K)).opensRange ≤ (infinity (K := K)).opensRange)).op q)
      ((moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.map
        (homOfLE (inf_le_left : (affine (K := K)).opensRange ⊓ (infinity (K := K)).opensRange ≤ (affine (K := K)).opensRange)).op p))

 theorem nativeReciprocalBaseFrameTransitionDegree_independent
    (M : NativeGeometricLine (base (K := K)))
    (p p' : (moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.obj (op (affine (K := K)).opensRange))
    (q q' : (moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.obj (op (infinity (K := K)).opensRange)) :
    nativeReciprocalBaseFrameTransitionDegree M p' q' =
      nativeReciprocalBaseFrameTransitionDegree M p q := by
  let X := base (K := K)
  let P := nativeGeometricLineFrameTorsor X M
  let i : (affine (K := K)).opensRange ⊓ (infinity (K := K)).opensRange ⟶ (affine (K := K)).opensRange := homOfLE inf_le_left
  let j : (affine (K := K)).opensRange ⊓ (infinity (K := K)).opensRange ⟶ (infinity (K := K)).opensRange := homOfLE inf_le_right
  let D := nativeReciprocalBaseOverlapUnitDegree (K := K)
  let a := P.carrier.obj.map i.op p
  let a' := P.carrier.obj.map i.op p'
  let b := P.carrier.obj.map j.op q
  let b' := P.carrier.obj.map j.op q'
  have ha : D (P.difference a a') = 0 :=
    (congrArg D (P.difference_naturality i.op p p').symm).trans
      (nativeReciprocalBaseOverlapUnitDegree_affine (P.difference p p'))
  have hb : D (P.difference b' b) = 0 :=
    (congrArg D (P.difference_naturality j.op q' q).symm).trans
      (nativeReciprocalBaseOverlapUnitDegree_infinity (P.difference q' q))
  change D (P.difference b' a') = D (P.difference b a)
  rw [P.difference_trans b' b a', P.difference_trans b a a',
    map_add, map_add, ha, hb, add_zero, zero_add]

 theorem nativeReciprocalBaseFrameTransitionDegree_iso
    (M N : NativeGeometricLine (base (K := K))) (e : M.val ≅ N.val)
    (p : (moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.obj (op (affine (K := K)).opensRange))
    (q : (moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.obj (op (infinity (K := K)).opensRange)) :
    nativeReciprocalBaseFrameTransitionDegree N
      ((moduleLineFrameIsoMap (base (K := K)).sheaf e).hom.app (op (affine (K := K)).opensRange) p)
      ((moduleLineFrameIsoMap (base (K := K)).sheaf e).hom.app (op (infinity (K := K)).opensRange) q) =
      nativeReciprocalBaseFrameTransitionDegree M p q := by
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
  exact congrArg (nativeReciprocalBaseOverlapUnitDegree (K := K)) h

theorem nativeReciprocalBaseUnitLineFrameTransition_constant
    (p : (moduleLineFrameSheaf (base (K := K)).sheaf
      (nativeGeometricLineUnit (base (K := K))).val).obj.obj (op affine.opensRange))
    (q : (moduleLineFrameSheaf (base (K := K)).sheaf
      (nativeGeometricLineUnit (base (K := K))).val).obj.obj (op infinity.opensRange)) :
    ∃ c : K, c ≠ 0 ∧
      nativeGeometricLineFrameTransition (base (K := K))
        (nativeGeometricLineUnit (base (K := K))) affine.opensRange infinity.opensRange p q =
      structuralConstantSection (base (K := K)) (schemeGlobalConstants structureMap)
        (affine.opensRange ⊓ infinity.opensRange) c := by
  let X := base (K := K)
  let M := nativeGeometricLineUnit X
  let W : X.Opens := (affine (K := K)).opensRange ⊓ (infinity (K := K)).opensRange
  let i : W ⟶ (affine (K := K)).opensRange := homOfLE inf_le_left
  let j : W ⟶ (infinity (K := K)).opensRange := homOfLE inf_le_right
  let k := schemeGlobalConstants (structureMap (K := K))
  obtain ⟨a, ha, hp⟩ := nativePolynomialChartUnitLineFrame_coefficient_is_base_constant
    K affine structureMap affine_structure p
  obtain ⟨b, hb, hq⟩ := nativePolynomialChartUnitLineFrame_coefficient_is_base_constant
    K infinity structureMap infinity_structure q
  let p' := (moduleLineFrameSheaf X.sheaf M.val).obj.map i.op p
  let q' := (moduleLineFrameSheaf X.sheaf M.val).obj.map j.op q
  have hp' : nativeUnitLineFrameCoefficient X W p' =
      structuralConstantSection X k W a :=
    (nativeUnitLineFrameCoefficient_restrict X i p).trans
      ((congrArg (X.presheaf.map i.op) hp).trans (structuralConstantSection_res X k i a))
  have hq' : nativeUnitLineFrameCoefficient X W q' =
      structuralConstantSection X k W b :=
    (nativeUnitLineFrameCoefficient_restrict X j q).trans
      ((congrArg (X.presheaf.map j.op) hq).trans (structuralConstantSection_res X k j b))
  let r := nativeGeometricLineFrameTransition X M affine.opensRange infinity.opensRange p q
  have hr : r * structuralConstantSection X k W b = structuralConstantSection X k W a := by
    have h := nativeUnitLineFrameDifference_coefficient X W q' p'
    rw [hq', hp'] at h
    exact h
  have hc : structuralConstantSection X k W (a / b) *
      structuralConstantSection X k W b = structuralConstantSection X k W a := by
    rw [← map_mul, div_mul_cancel₀ a hb]
  have hu : IsUnit (structuralConstantSection X k W b) :=
    IsUnit.map (structuralConstantSection X k W) (isUnit_iff_ne_zero.mpr hb)
  exact ⟨a / b, div_ne_zero ha hb, hu.mul_right_cancel (hr.trans hc.symm)⟩

theorem nativeReciprocalBasePicardMk_zero_of_constant_transition
    (M : NativeGeometricLine (base (K := K))) (a : K) (ha : a ≠ 0)
    (hr : nativeGeometricLineFrameTransition (base (K := K)) M
      affine.opensRange infinity.opensRange
      (nativeReciprocalBaseAffineLineFrame M) (nativeReciprocalBaseInfinityLineFrame M) =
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
    nativeReciprocalCharts_cover (nativeReciprocalBaseAffineLineFrame M)
    (nativeReciprocalBaseInfinityLineFrame M) (Additive.ofMul aa)
  change (P.difference
      ((moduleLineFrameSheaf X.sheaf M.val).obj.map (homOfLE inf_le_right).op
        (nativeReciprocalBaseInfinityLineFrame M))
      ((moduleLineFrameSheaf X.sheaf M.val).obj.map i.op
        (nativeReciprocalBaseAffineLineFrame M)) : Additive ((Γ(X, U ⊓ V))ˣ)) =
    (F.obj.map i.op (Additive.ofMul aa) : Additive ((Γ(X, U ⊓ V))ˣ))
  apply Additive.ext
  apply Units.ext
  exact hr.trans hA.symm

 def nativeReciprocalBaseLineTransitionDegree
    (M : NativeGeometricLine (base (K := K))) : ℤ :=
  nativeReciprocalBaseFrameTransitionDegree M
    (nativeReciprocalBaseAffineLineFrame M) (nativeReciprocalBaseInfinityLineFrame M)

 theorem nativeReciprocalBaseLineTransitionDegree_iso
    (M N : NativeGeometricLine (base (K := K))) (e : M.val ≅ N.val) :
    nativeReciprocalBaseLineTransitionDegree M = nativeReciprocalBaseLineTransitionDegree N :=
  (nativeReciprocalBaseFrameTransitionDegree_iso M N e
    (nativeReciprocalBaseAffineLineFrame M) (nativeReciprocalBaseInfinityLineFrame M)).symm.trans
      (nativeReciprocalBaseFrameTransitionDegree_independent N
        (nativeReciprocalBaseAffineLineFrame N)
        ((moduleLineFrameIsoMap (base (K := K)).sheaf e).hom.app (op affine.opensRange)
          (nativeReciprocalBaseAffineLineFrame M))
        (nativeReciprocalBaseInfinityLineFrame N)
        ((moduleLineFrameIsoMap (base (K := K)).sheaf e).hom.app (op infinity.opensRange)
          (nativeReciprocalBaseInfinityLineFrame M)))

 theorem nativeReciprocalBaseFrameTransitionDegree_tensor
    (M N : NativeGeometricLine (base (K := K)))
    (p : (moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.obj (op affine.opensRange))
    (q : (moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.obj (op infinity.opensRange))
    (a : (moduleLineFrameSheaf (base (K := K)).sheaf N.val).obj.obj (op affine.opensRange))
    (b : (moduleLineFrameSheaf (base (K := K)).sheaf N.val).obj.obj (op infinity.opensRange)) :
    nativeReciprocalBaseFrameTransitionDegree (nativeGeometricLineTensor (base (K := K)) M N)
      (moduleTensorLineFrame (base (K := K)).sheaf M.val N.val affine.opensRange p a)
      (moduleTensorLineFrame (base (K := K)).sheaf M.val N.val infinity.opensRange q b) =
      nativeReciprocalBaseFrameTransitionDegree M p q + nativeReciprocalBaseFrameTransitionDegree N a b := by
  let X := base (K := K)
  let U := (affine (K := K)).opensRange
  let V := (infinity (K := K)).opensRange
  let D := nativeReciprocalBaseOverlapUnitDegree (K := K)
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

 theorem nativeReciprocalBaseLineTransitionDegree_tensor
    (M N : NativeGeometricLine (base (K := K))) :
    nativeReciprocalBaseLineTransitionDegree (nativeGeometricLineTensor (base (K := K)) M N) =
      nativeReciprocalBaseLineTransitionDegree M + nativeReciprocalBaseLineTransitionDegree N := by
  let T := nativeGeometricLineTensor (base (K := K)) M N
  let p := moduleTensorLineFrame (base (K := K)).sheaf M.val N.val affine.opensRange
    (nativeReciprocalBaseAffineLineFrame M) (nativeReciprocalBaseAffineLineFrame N)
  let q := moduleTensorLineFrame (base (K := K)).sheaf M.val N.val infinity.opensRange
    (nativeReciprocalBaseInfinityLineFrame M) (nativeReciprocalBaseInfinityLineFrame N)
  exact (nativeReciprocalBaseFrameTransitionDegree_independent T p
    (nativeReciprocalBaseAffineLineFrame T) q (nativeReciprocalBaseInfinityLineFrame T)).trans
      (nativeReciprocalBaseFrameTransitionDegree_tensor M N _ _ _ _)

 theorem nativeReciprocalBaseLineTransitionDegree_unit :
    nativeReciprocalBaseLineTransitionDegree (nativeGeometricLineUnit (base (K := K))) = 0 := by
  obtain ⟨a, ha, h⟩ := nativeReciprocalBaseUnitLineFrameTransition_constant
    (nativeReciprocalBaseAffineLineFrame (nativeGeometricLineUnit (base (K := K))))
    (nativeReciprocalBaseInfinityLineFrame (nativeGeometricLineUnit (base (K := K))))
  exact nativeReciprocalBaseOverlapUnitDegree_constant _ a ha h

 def nativeReciprocalBasePicardTransitionDegree : NativeGeometricPicard (base (K := K)) →+ ℤ where
  toFun := Quotient.lift nativeReciprocalBaseLineTransitionDegree
    (fun M N h => nativeReciprocalBaseLineTransitionDegree_iso M N h.some)
  map_zero' := nativeReciprocalBaseLineTransitionDegree_unit
  map_add' x y := by
    refine Quotient.inductionOn₂ x y (fun M N => ?_)
    exact nativeReciprocalBaseLineTransitionDegree_tensor M N

 theorem nativeReciprocalBasePicardTransitionDegree_mk
    (M : NativeGeometricLine (base (K := K))) :
    nativeReciprocalBasePicardTransitionDegree (nativeGeometricPicardMk (base (K := K)) M) =
      nativeLaurentUnitExponent (nativeReciprocalBaseLaurentLineTransitionUnit M) := rfl

 theorem nativeReciprocalBasePicardTransitionDegree_eq_zero_iff
    (x : NativeGeometricPicard (base (K := K))) :
    nativeReciprocalBasePicardTransitionDegree x = 0 ↔ x = 0 := by
  constructor
  · revert x
    intro x
    refine Quotient.inductionOn x (fun M => ?_)
    intro hx
    let f := nativeReciprocalBaseLaurentLineTransitionUnit M
    have he : nativeLaurentUnitExponent f = 0 := hx
    obtain ⟨a, ha, hf⟩ := nativeLaurentUnitExponent_spec f
    have hf' : f.val = LaurentPolynomial.C a := by
      rw [he, LaurentPolynomial.T_zero, mul_one] at hf
      exact hf
    let E := (nativeReciprocalBaseOverlapSectionsIso (K := K)).commRingCatIsoToRingEquiv
    have hr : nativeGeometricLineFrameTransition (base (K := K)) M
        affine.opensRange infinity.opensRange (nativeReciprocalBaseAffineLineFrame M)
        (nativeReciprocalBaseInfinityLineFrame M) =
      structuralConstantSection (base (K := K)) (schemeGlobalConstants structureMap)
        (affine.opensRange ⊓ infinity.opensRange) a := by
      apply E.injective
      exact hf'.trans (nativeReciprocalBaseOverlapSectionsIso_constant a).symm
    exact nativeReciprocalBasePicardMk_zero_of_constant_transition M a ha hr
  · rintro rfl
    exact map_zero _

 theorem nativeReciprocalBasePicardTransitionDegree_injective :
    Function.Injective (nativeReciprocalBasePicardTransitionDegree (K := K)) := by
  intro x y h
  apply sub_eq_zero.mp
  apply (nativeReciprocalBasePicardTransitionDegree_eq_zero_iff (x - y)).mp
  rw [map_sub, h, sub_self]

 def nativeReciprocalBaseOverlapMonomialUnit (d : ℤ) :
    (Γ(base (K := K), (affine (K := K)).opensRange ⊓
      (infinity (K := K)).opensRange))ˣ :=
  Units.map (nativeReciprocalBaseOverlapSectionsIso (K := K)).commRingCatIsoToRingEquiv.symm.toMonoidHom
    ⟨LaurentPolynomial.T d, LaurentPolynomial.T (-d),
      by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
      by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩

 theorem nativeReciprocalBaseOverlapMonomialUnit_degree (d : ℤ) :
    nativeReciprocalBaseOverlapUnitDegree
      (show Additive ((Γ(base (K := K), (affine (K := K)).opensRange ⊓
        (infinity (K := K)).opensRange))ˣ) from
          nativeReciprocalBaseOverlapMonomialUnit (K := K) d) = d := by
  let E := (nativeReciprocalBaseOverlapSectionsIso (K := K)).commRingCatIsoToRingEquiv
  let a := Units.map E.toMonoidHom (nativeReciprocalBaseOverlapMonomialUnit (K := K) d)
  change nativeLaurentUnitExponent a = d
  apply nativeLaurentUnitExponent_eq a (one_ne_zero : (1 : K) ≠ 0)
  change E (E.symm (LaurentPolynomial.T d)) = LaurentPolynomial.C 1 * LaurentPolynomial.T d
  rw [E.apply_symm_apply, map_one, one_mul]

 def nativeReciprocalBaseMonomialLine (d : ℤ) : NativeGeometricLine (base (K := K)) :=
  nativeBinaryOpenUnitClutchingLine (affine (K := K)).opensRange (infinity (K := K)).opensRange
    (nativeReciprocalBaseOverlapMonomialUnit (K := K) d)
    (nativeReciprocalCharts_cover (K := K))

 def nativeReciprocalBaseMonomialLine_affineFrame (d : ℤ) :=
  nativeBinaryOpenUnitClutchingLeftFrame (affine (K := K)).opensRange
    (infinity (K := K)).opensRange (nativeReciprocalBaseOverlapMonomialUnit (K := K) d)
    (nativeReciprocalCharts_cover (K := K))

 def nativeReciprocalBaseMonomialLine_infinityFrame (d : ℤ) :=
  nativeBinaryOpenUnitClutchingRightFrame (affine (K := K)).opensRange
    (infinity (K := K)).opensRange (nativeReciprocalBaseOverlapMonomialUnit (K := K) d)
    (nativeReciprocalCharts_cover (K := K))

 theorem nativeReciprocalBaseMonomialLine_frameTransition (d : ℤ) :
    nativeGeometricLineFrameTransition (base (K := K)) (nativeReciprocalBaseMonomialLine (K := K) d)
      (affine (K := K)).opensRange (infinity (K := K)).opensRange
      (nativeReciprocalBaseMonomialLine_affineFrame (K := K) d)
      (nativeReciprocalBaseMonomialLine_infinityFrame (K := K) d) =
    (nativeReciprocalBaseOverlapMonomialUnit (K := K) d).val :=
  nativeBinaryOpenUnitClutchingFrameTransition _ _ _ (nativeReciprocalCharts_cover (K := K))

 theorem nativeReciprocalBaseMonomialLine_degree (d : ℤ) :
    nativeReciprocalBasePicardTransitionDegree
      (nativeGeometricPicardMk (base (K := K)) (nativeReciprocalBaseMonomialLine (K := K) d)) = d := by
  let X := base (K := K)
  let M := nativeReciprocalBaseMonomialLine (K := K) d
  let p := nativeReciprocalBaseMonomialLine_affineFrame (K := K) d
  let q := nativeReciprocalBaseMonomialLine_infinityFrame (K := K) d
  let D := nativeReciprocalBaseOverlapUnitDegree (K := K)
  let P := nativeGeometricLineFrameTorsor X M
  let i := homOfLE (inf_le_left : (affine (K := K)).opensRange ⊓
    (infinity (K := K)).opensRange ≤ (affine (K := K)).opensRange)
  let j := homOfLE (inf_le_right : (affine (K := K)).opensRange ⊓
    (infinity (K := K)).opensRange ≤ (infinity (K := K)).opensRange)
  have ht : P.difference (P.carrier.obj.map j.op q) (P.carrier.obj.map i.op p) =
      (show Additive ((Γ(X, (affine (K := K)).opensRange ⊓
        (infinity (K := K)).opensRange))ˣ) from nativeReciprocalBaseOverlapMonomialUnit (K := K) d) := by
    apply Additive.ext
    apply Units.ext
    exact nativeReciprocalBaseMonomialLine_frameTransition (K := K) d
  have hc : nativeReciprocalBaseFrameTransitionDegree M p q = d :=
    (congrArg D ht).trans (nativeReciprocalBaseOverlapMonomialUnit_degree (K := K) d)
  change nativeReciprocalBaseLineTransitionDegree M = d
  exact (nativeReciprocalBaseFrameTransitionDegree_independent M p
    (nativeReciprocalBaseAffineLineFrame M) q (nativeReciprocalBaseInfinityLineFrame M)).trans hc

 theorem nativeReciprocalBasePicardTransitionDegree_surjective :
    Function.Surjective (nativeReciprocalBasePicardTransitionDegree (K := K)) := by
  intro d
  exact ⟨nativeGeometricPicardMk (base (K := K)) (nativeReciprocalBaseMonomialLine (K := K) d),
    nativeReciprocalBaseMonomialLine_degree (K := K) d⟩

 def nativeReciprocalBasePicardIntegerEquiv : NativeGeometricPicard (base (K := K)) ≃+ ℤ :=
  AddEquiv.ofBijective (nativeReciprocalBasePicardTransitionDegree (K := K))
    ⟨nativeReciprocalBasePicardTransitionDegree_injective,
      nativeReciprocalBasePicardTransitionDegree_surjective⟩

end Suzuki.OriginalAiryReciprocalBase
