/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryInfinityFibreLocation
import Ladic.OriginalSuzukiAiryNormalGlobalIntegral
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Valuation.LocalSubring

/-! The stalk at the valuative centre is the second infinity DVR. The
common fraction field and its generic map are constructed from the original
affine Witt algebra, and valuation domination proves bijectivity. -/
noncomputable section
namespace Suzuki
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct nonZeroDivisors
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 2]

local instance originalAiryNativeInfinityAffineIntegral (n : ℕ) (a : K) :
    IsIntegral (originalAiryAffineScheme n a) := by
  change IsIntegral (Spec (.of (OriginalAiryAffineAlgebra n a)))
  infer_instance

local instance originalAiryNativeInfinityAffineIrreducible (n : ℕ) (a : K) :
    IrreducibleSpace (originalAiryAffineScheme n a) := by
  change IrreducibleSpace (Spec (.of (OriginalAiryAffineAlgebra n a)))
  infer_instance

theorem originalAiryInfinityAffine_isFractionRing (n : ℕ) (a : K) :
    letI := (originalAiryInfinityAffineFieldHom (K := K) n a).toAlgebra
    IsFractionRing (OriginalAiryAffineAlgebra n a)
      (FractionRing (OriginalAirySecondInfinityLocalRing K n a)) := by
  let A := OriginalAiryAffineAlgebra n a
  let F := FractionRing (OriginalAirySecondInfinityLocalRing K n a)
  let f : A →+* F := originalAiryInfinityAffineFieldHom n a
  letI : Algebra A F := f.toAlgebra
  letI : Module A F := Algebra.toModule
  letI : SMul A F := Algebra.toSMul
  let T := RatFunc K ⊗[K[X]] A
  letI : Algebra A T := Algebra.TensorProduct.rightAlgebra
  letI : Module A T := Algebra.toModule
  letI : SMul A T := Algebra.toSMul
  let E : T ≃+* F := (wittBaseChangeEquiv (B := RatFunc K)
    (actualAiryParameterPhase n a)).toRingEquiv.trans
      (originalAiryFullInfinityLocalFieldEquiv n a).symm
  have hcoeff (z : A) : E (algebraMap A T z) = f z := by
    have hh := DFunLike.congr_fun
      (wittTensorForward_includeRight (B := RatFunc K) (actualAiryParameterPhase n a)) z
    exact congrArg (originalAiryFullInfinityLocalFieldEquiv n a).symm hh
  let Eₐ : T ≃ₐ[A] F := AlgEquiv.ofRingEquiv (f := E) hcoeff
  let S := Algebra.algebraMapSubmonoid A (nonZeroDivisors K[X])
  letI : IsLocalization S T := IsLocalization.tensorRight (RatFunc K) (nonZeroDivisors K[X])
  letI : IsLocalization S F := IsLocalization.isLocalization_of_algEquiv S Eₐ
  letI : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).mpr
    ((originalAiryFullInfinityLocalFieldEquiv n a).symm.injective.comp
      (wittBaseChangeHom_injective (B := RatFunc K) (actualAiryParameterPhase n a)
        (IsFractionRing.injective K[X] (RatFunc K))))
  apply IsFractionRing.of_field
  intro z
  obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj S z
  exact ⟨x, y, (eq_div_iff (IsLocalization.map_units F y).ne_zero).mpr hxy⟩

def originalAiryGlobalToAffineFunctionField (n : ℕ) (a : K) :
    (originalAiryNormalGlobalScheme n a).functionField ≃+*
      (originalAiryAffineScheme n a).functionField := by
  let X := originalAiryNormalGlobalScheme n a
  let Y := Spec (.of (OriginalAiryAffineAlgebra n a))
  let j := originalAiryNormalAffineToGlobal (K := K) n a
  letI : IsOpenImmersion j := originalAiryNormalAffineToGlobal_open n a
  let y := genericPoint Y
  have hy : j y = genericPoint X := genericPoint_eq_of_isOpenImmersion j
  let r : X.functionField ⟶ Y.functionField :=
    (X.presheaf.stalkCongr (Inseparable.of_eq hy.symm)).hom ≫ j.stalkMap y
  letI : IsIso (j.stalkMap y) := inferInstance
  letI : IsIso r := inferInstanceAs (IsIso
    ((X.presheaf.stalkCongr (Inseparable.of_eq hy.symm)).hom ≫ j.stalkMap y))
  exact (asIso r).commRingCatIsoToRingEquiv

theorem originalAiryGlobalToAffineFunctionField_generic (n : ℕ) (a : K) :
    Spec.map (CommRingCat.ofHom (originalAiryGlobalToAffineFunctionField n a).toRingHom) ≫
      (originalAiryNormalGlobalScheme n a).fromSpecStalk
        (genericPoint (originalAiryNormalGlobalScheme n a)) =
      (originalAiryAffineScheme n a).fromSpecStalk
        (genericPoint (originalAiryAffineScheme n a)) ≫ originalAiryNormalAffineToGlobal n a := by
  let X := originalAiryNormalGlobalScheme n a
  let Y := Spec (.of (OriginalAiryAffineAlgebra n a))
  let j := originalAiryNormalAffineToGlobal (K := K) n a
  letI : IsOpenImmersion j := originalAiryNormalAffineToGlobal_open n a
  let y := genericPoint Y
  have hy : j y = genericPoint X := genericPoint_eq_of_isOpenImmersion j
  have hc : Spec.map (X.presheaf.stalkCongr (Inseparable.of_eq hy.symm)).hom ≫
      X.fromSpecStalk (genericPoint X) = X.fromSpecStalk (j y) := by
    rw [TopCat.Presheaf.stalkCongr_hom]
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk _
  change Spec.map ((X.presheaf.stalkCongr (Inseparable.of_eq hy.symm)).hom ≫ j.stalkMap y) ≫
    X.fromSpecStalk (genericPoint X) = _
  rw [Spec.map_comp, Category.assoc, hc]
  exact Scheme.SpecMap_stalkMap_fromSpecStalk j

def originalAiryInfinityGlobalFunctionFieldEquiv (n : ℕ) (a : K) :
    (originalAiryNormalGlobalScheme n a).functionField ≃+*
      FractionRing (OriginalAirySecondInfinityLocalRing K n a) := by
  let A := OriginalAiryAffineAlgebra n a
  let F := FractionRing (OriginalAirySecondInfinityLocalRing K n a)
  let R : CommRingCat := .of A
  let Y := Spec R
  letI : IsIntegral Y := by
    change IsIntegral (Spec (.of A))
    infer_instance
  letI : Algebra A Y.functionField :=
    (StructureSheaf.toStalk R (genericPoint Y)).hom.toAlgebra
  letI : IsFractionRing A Y.functionField := functionField_isFractionRing_of_affine R
  letI : Algebra A F := (originalAiryInfinityAffineFieldHom n a).toAlgebra
  letI : IsFractionRing A F := originalAiryInfinityAffine_isFractionRing n a
  let E : Y.functionField ≃ₐ[A] F :=
    (FractionRing.algEquiv A Y.functionField).symm.trans (FractionRing.algEquiv A F)
  exact (originalAiryGlobalToAffineFunctionField n a).trans E.toRingEquiv

theorem originalAiryInfinityGlobalFunctionFieldEquiv_generic (n : ℕ) (a : K) :
    Spec.map (CommRingCat.ofHom (originalAiryInfinityGlobalFunctionFieldEquiv n a).toRingHom) ≫
      (originalAiryNormalGlobalScheme n a).fromSpecStalk
        (genericPoint (originalAiryNormalGlobalScheme n a)) = originalAiryInfinityGenericMap n a := by
  let A := OriginalAiryAffineAlgebra n a
  let F := FractionRing (OriginalAirySecondInfinityLocalRing K n a)
  let R : CommRingCat := .of A
  let Y := Spec R
  letI : IsIntegral Y := by
    change IsIntegral (Spec (.of A))
    infer_instance
  letI : Algebra A Y.functionField :=
    (StructureSheaf.toStalk R (genericPoint Y)).hom.toAlgebra
  letI : IsFractionRing A Y.functionField := functionField_isFractionRing_of_affine R
  letI : Algebra A F := (originalAiryInfinityAffineFieldHom n a).toAlgebra
  letI : IsFractionRing A F := originalAiryInfinityAffine_isFractionRing n a
  let E : Y.functionField ≃ₐ[A] F :=
    (FractionRing.algEquiv A Y.functionField).symm.trans (FractionRing.algEquiv A F)
  have hcomp : StructureSheaf.toStalk R (genericPoint Y) ≫
      CommRingCat.ofHom E.toRingHom =
      CommRingCat.ofHom (originalAiryInfinityAffineFieldHom n a) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact E.commutes z
  have hfrom : Y.fromSpecStalk (genericPoint Y) =
      Spec.map (StructureSheaf.toStalk R (genericPoint Y)) := Spec.fromSpecStalk_eq' R (genericPoint Y)
  have hE : Spec.map (CommRingCat.ofHom E.toRingHom) ≫
      Y.fromSpecStalk (genericPoint Y) =
      Spec.map (CommRingCat.ofHom (originalAiryInfinityAffineFieldHom n a)) :=
    (congrArg (fun z => Spec.map (CommRingCat.ofHom E.toRingHom) ≫ z) hfrom).trans
      ((Spec.map_comp (StructureSheaf.toStalk R (genericPoint Y))
        (CommRingCat.ofHom E.toRingHom)).symm.trans (congrArg Spec.map hcomp))
  let G := originalAiryGlobalToAffineFunctionField (K := K) n a
  let j := originalAiryNormalAffineToGlobal (K := K) n a
  have hG : Spec.map (CommRingCat.ofHom G.toRingHom) ≫
      (originalAiryNormalGlobalScheme n a).fromSpecStalk
        (genericPoint (originalAiryNormalGlobalScheme n a)) =
      Y.fromSpecStalk (genericPoint Y) ≫ j :=
    originalAiryGlobalToAffineFunctionField_generic n a
  change Spec.map (CommRingCat.ofHom G.toRingHom ≫
    CommRingCat.ofHom E.toRingHom) ≫ _ = _
  exact (congrArg (fun z => z ≫ (originalAiryNormalGlobalScheme n a).fromSpecStalk
      (genericPoint (originalAiryNormalGlobalScheme n a)))
      (Spec.map_comp (CommRingCat.ofHom G.toRingHom) (CommRingCat.ofHom E.toRingHom))).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (fun z => Spec.map (CommRingCat.ofHom E.toRingHom) ≫ z) hG).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun z => z ≫ j) hE))))

theorem originalAiryInfinityNativeStalk_bijective (n : ℕ) (a : K) :
    Function.Bijective (Scheme.stalkClosedPointTo (originalAiryInfinityProperCentre n a)).hom := by
  let X := originalAiryNormalGlobalScheme n a
  let R := OriginalAirySecondInfinityLocalRing K n a
  let F := FractionRing R
  let g : Spec (.of R) ⟶ X := originalAiryInfinityProperCentre n a
  let c := g (IsLocalRing.closedPoint R)
  let S := X.presheaf.stalk c
  let f : S →+* R := (Scheme.stalkClosedPointTo g).hom
  let m : R →+* F := algebraMap R F
  let E := originalAiryInfinityGlobalFunctionFieldEquiv (K := K) n a
  let h : S →+* F := E.toRingHom.comp (algebraMap S X.functionField)
  letI : Algebra S F := h.toAlgebra
  let e : X.functionField ≃ₐ[S] F := AlgEquiv.ofRingEquiv (f := E) (fun _ => rfl)
  letI : IsFractionRing S F := IsFractionRing.of_algEquiv e
  letI : ValuationRing S := (originalAiryNormalGlobal_stalk_valuation n a c)
  have hg : Spec.map (CommRingCat.ofHom (m.comp f)) ≫ X.fromSpecStalk c =
      originalAiryInfinityGenericMap n a := by
    have hc : Spec.map (CommRingCat.ofHom f) ≫ X.fromSpecStalk c = g :=
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk g
    have hmap : Spec.map (CommRingCat.ofHom (m.comp f)) =
        Spec.map (CommRingCat.ofHom m) ≫ Spec.map (CommRingCat.ofHom f) :=
      Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom m)
    exact (congrArg (fun z => z ≫ X.fromSpecStalk c) hmap).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun z => Spec.map (CommRingCat.ofHom m) ≫ z) hc).trans
          (originalAiryInfinityProperCentre_generic n a)))
  have hh : Spec.map (CommRingCat.ofHom h) ≫ X.fromSpecStalk c =
      originalAiryInfinityGenericMap n a := by
    change Spec.map (CommRingCat.ofHom (algebraMap S X.functionField) ≫
      CommRingCat.ofHom E.toRingHom) ≫ X.fromSpecStalk c = _
    rw [Spec.map_comp, Category.assoc]
    have hs : Spec.map (CommRingCat.ofHom (algebraMap S X.functionField)) ≫
        X.fromSpecStalk c = X.fromSpecStalk (genericPoint X) :=
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes c)
    rw [hs]
    exact originalAiryInfinityGlobalFunctionFieldEquiv_generic n a
  have hspec : Spec.map (CommRingCat.ofHom (m.comp f)) = Spec.map (CommRingCat.ofHom h) :=
    (cancel_mono (X.fromSpecStalk c)).mp (hg.trans hh.symm)
  have hm : m.comp f = h := congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
  have hb := bijective_rangeRestrict_comp_of_valuationRing f m hm
  refine ⟨?_, ?_⟩
  · exact Function.Injective.of_comp (f := m.rangeRestrict) hb.1
  · intro r
    obtain ⟨s, hs⟩ := hb.2 (m.rangeRestrict r)
    exact ⟨s, (IsFractionRing.injective R F) (congrArg Subtype.val hs)⟩

def originalAiryInfinityNativeStalkEquiv (n : ℕ) (a : K) :
    (originalAiryNormalGlobalScheme n a).presheaf.stalk
      (originalAiryInfinityProperCentre n a (IsLocalRing.closedPoint (OriginalAirySecondInfinityLocalRing K n a)))
      ≃+* OriginalAirySecondInfinityLocalRing K n a :=
  RingEquiv.ofBijective (Scheme.stalkClosedPointTo (originalAiryInfinityProperCentre n a)).hom
    (originalAiryInfinityNativeStalk_bijective n a)

end Suzuki
