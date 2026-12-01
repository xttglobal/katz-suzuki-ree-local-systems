/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryInfinityProperCentre
import Mathlib.RingTheory.Polynomial.Ideal

/-! The valuative centre retains the original reciprocal base coordinate.
The coordinate is the image of the first infinity parameter in the second
DVR, rather than an independently chosen map to the base. -/
noncomputable section
namespace Suzuki
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]
open scoped LaurentPolynomial

theorem originalAiryFullInfinityFunctionFieldEquiv_firstBase (n : ℕ) (a : K)
    (r : OriginalAiryFirstInfinityLocalRing K n) :
    originalAiryFullInfinityFunctionFieldEquiv n a
      (algebraMap (OriginalAiryFirstInfinityLocalRing K n)
        (FractionRing (OriginalAirySecondInfinityAlgebra K n a)) r) =
      algebraMap (OriginalAiryGenericFirstStage K n a)
        (WittAlgebra (originalAiryGenericWittPhase n a))
        ((originalAiryActualFirstStageEquiv n a).symm
          (originalAiryFirstLocalFunctionFieldEquiv n
            (algebraMap (OriginalAiryFirstInfinityLocalRing K n)
              (OriginalAiryFirstLocalField K n) r))) := by
  let R := OriginalAiryFirstInfinityLocalRing K n
  let F := OriginalAiryFirstLocalField K n
  let A := OriginalAirySecondInfinityAlgebra K n a
  let B := OriginalAiryGenericFirstStage K n a
  let G := OriginalAiryFirstASField K n
  let W := WittAlgebra (originalAiryGenericWittPhase n a)
  let P := originalAirySecondInfinityFractionParameter n a
  let Q := originalAiryFixedShiftedParameter n a
  let S := originalAiryGenericShiftedParameter n a
  let E := originalAiryFirstLocalFunctionFieldEquiv (K := K) n
  let e := originalAiryActualFirstStageEquiv (K := K) n a
  let b : B := e.symm (E (algebraMap R F r))
  let T₁ : FractionRing A ≃+* ASAlgebra Q :=
    (originalAirySecondInfinityFunctionFieldEquiv n a).trans
      (originalAirySecondInfinityToFixedPresentation n a)
  let T₂ : W ≃+* ASAlgebra Q :=
    (originalAiryGenericShiftedPresentation n a).toRingEquiv.trans
      (originalAiryOriginalShiftedToFixedPresentation n a)
  have hf : originalAirySecondInfinityFunctionFieldEquiv n a
      (algebraMap R (FractionRing A) r) =
      algebraMap F (ASAlgebra P) (algebraMap R F r) := by
    have hh := (IsFractionRing.lift_algebraMap (K := FractionRing A)
      (g := originalAirySecondInfinityFieldMap n a)
      (originalAirySecondInfinityFieldMap_injective n a) (algebraMap R A r)).trans
        (originalAirySecondInfinityFieldMap_base n a r)
    have hl : originalAirySecondInfinityFunctionFieldEquiv n a
        (algebraMap A (FractionRing A) (algebraMap R A r)) =
        algebraMap R (ASAlgebra P) r := hh
    exact ((congrArg (originalAirySecondInfinityFunctionFieldEquiv n a)
      (IsScalarTower.algebraMap_apply R A (FractionRing A) r)).trans hl).trans
        (IsScalarTower.algebraMap_apply R F (ASAlgebra P) r)
  have h₁ : T₁ (algebraMap R (FractionRing A) r) =
      algebraMap G (ASAlgebra Q) (E (algebraMap R F r)) := by
    change originalAirySecondInfinityToFixedPresentation n a
      (originalAirySecondInfinityFunctionFieldEquiv n a (algebraMap R (FractionRing A) r)) = _
    rw [hf]
    unfold originalAirySecondInfinityToFixedPresentation
    rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_of,
      ← AdjoinRoot.algebraMap_eq]
    rfl
  have h₂ : T₂ (algebraMap B W b) =
      algebraMap G (ASAlgebra Q) (E (algebraMap R F r)) := by
    have hs : originalAiryGenericShiftedPresentation n a (algebraMap B W b) =
        algebraMap B (ASAlgebra S) b :=
      (originalAiryGenericShiftedPresentation n a).commutes b
    change originalAiryOriginalShiftedToFixedPresentation n a
      (originalAiryGenericShiftedPresentation n a (algebraMap B W b)) = _
    rw [hs]
    unfold originalAiryOriginalShiftedToFixedPresentation
    rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_of,
      ← AdjoinRoot.algebraMap_eq]
    exact congrArg (algebraMap G (ASAlgebra Q)) (e.apply_symm_apply _)
  change T₂.symm (T₁ (algebraMap R (FractionRing A) r)) = algebraMap B W b
  apply T₂.injective
  exact (T₂.apply_symm_apply _).trans (h₁.trans h₂.symm)

def originalAirySecondInfinityLocalT (n : ℕ) (a : K) :
    OriginalAirySecondInfinityLocalRing K n a :=
  algebraMap (OriginalAiryFirstInfinityLocalRing K n)
    (OriginalAirySecondInfinityLocalRing K n a) (originalAiryFirstInfinityLocalT n)

theorem originalAiryFullInfinityLocalFieldEquiv_T (n : ℕ) (a : K) :
    originalAiryFullInfinityLocalFieldEquiv n a
      (algebraMap (OriginalAirySecondInfinityLocalRing K n a)
        (FractionRing (OriginalAirySecondInfinityLocalRing K n a))
        (originalAirySecondInfinityLocalT n a)) =
      algebraMap (RatFunc K) (WittAlgebra (originalAiryGenericWittPhase n a)) RatFunc.X⁻¹ := by
  let R₁ := OriginalAiryFirstInfinityLocalRing K n
  let R₂ := OriginalAirySecondInfinityLocalRing K n a
  let A := OriginalAirySecondInfinityAlgebra K n a
  let B := OriginalAiryGenericFirstStage K n a
  let W := WittAlgebra (originalAiryGenericWittPhase n a)
  let G := OriginalAiryFirstASField K n
  let T := originalAiryFirstInfinityLocalT (K := K) n
  let e := originalAiryActualFirstStageEquiv (K := K) n a
  have hT : originalAiryFirstLocalFunctionFieldEquiv n
      (algebraMap R₁ (OriginalAiryFirstLocalField K n) T) =
      algebraMap (RatFunc K) G RatFunc.X⁻¹ := by
    have hh := (originalAiryFirstLocalFunctionFieldEquiv_chart (K := K) n
      (originalAiryFirstInfinityT (K := K) n)).trans
        (originalAiryFirstInfinityGenericMap_T (K := K) n)
    have ht : T = algebraMap (OriginalAiryFirstInfinityAlgebra K n) R₁
        (originalAiryFirstInfinityT (K := K) n) := rfl
    exact (congrArg (fun z : R₁ => originalAiryFirstLocalFunctionFieldEquiv n
      (algebraMap R₁ (OriginalAiryFirstLocalField K n) z)) ht).trans hh
  have hb : e.symm (algebraMap (RatFunc K) G RatFunc.X⁻¹) =
      algebraMap (RatFunc K) B RatFunc.X⁻¹ := e.symm.commutes _
  have hh := originalAiryFullInfinityFunctionFieldEquiv_firstBase n a T
  rw [hT, hb] at hh
  have hF : originalAiryFullInfinityFunctionFieldEquiv n a
      (algebraMap R₁ (FractionRing A) T) = algebraMap (RatFunc K) W RatFunc.X⁻¹ :=
    hh.trans (IsScalarTower.algebraMap_apply (RatFunc K) B W RatFunc.X⁻¹).symm
  let E : FractionRing R₂ ≃ₐ[R₂] FractionRing A := FractionRing.algEquiv R₂ (FractionRing A)
  letI : IsScalarTower R₁ R₂ (FractionRing A) := IsScalarTower.of_algebraMap_eq fun r =>
    (IsScalarTower.algebraMap_apply R₁ A (FractionRing A) r).trans
      ((IsScalarTower.algebraMap_apply A R₂ (FractionRing A) (algebraMap R₁ A r)).trans
        (congrArg (algebraMap R₂ (FractionRing A))
          (IsScalarTower.algebraMap_apply R₁ A R₂ r).symm))
  have hE : E (algebraMap R₂ (FractionRing R₂) (originalAirySecondInfinityLocalT n a)) =
      algebraMap R₁ (FractionRing A) T :=
    (E.commutes _).trans (IsScalarTower.algebraMap_apply R₁ R₂ (FractionRing A) T).symm
  change originalAiryFullInfinityFunctionFieldEquiv n a (E _) = _
  exact (congrArg (originalAiryFullInfinityFunctionFieldEquiv n a) hE).trans hF

def originalAiryInfinityInverseCoordinate (n : ℕ) (a : K) :
    K[X] →+* OriginalAirySecondInfinityLocalRing K n a :=
  Polynomial.eval₂RingHom (algebraMap K _) (originalAirySecondInfinityLocalT n a)

theorem originalAiryInfinityCoordinate_product (n : ℕ) (a : K) :
    algebraMap (OriginalAirySecondInfinityLocalRing K n a)
        (FractionRing (OriginalAirySecondInfinityLocalRing K n a))
        (originalAirySecondInfinityLocalT n a) *
      originalAiryInfinityAffineFieldHom n a
        (algebraMap K[X] (OriginalAiryAffineAlgebra n a) X) = 1 := by
  let R := OriginalAirySecondInfinityLocalRing K n a
  let F := FractionRing R
  let W := WittAlgebra (originalAiryGenericWittPhase n a)
  let E : F ≃+* W := originalAiryFullInfinityLocalFieldEquiv n a
  have hpos : E (originalAiryInfinityAffineFieldHom n a
      (algebraMap K[X] (OriginalAiryAffineAlgebra n a) X)) =
      algebraMap (RatFunc K) W RatFunc.X := by
    change E (E.symm ((wittBaseChangeHom (B := RatFunc K) (actualAiryParameterPhase n a))
      (algebraMap K[X] (OriginalAiryAffineAlgebra n a) X))) = _
    rw [E.apply_symm_apply]
    have hh := (wittBaseChangeHom (B := RatFunc K) (actualAiryParameterPhase n a)).commutes X
    exact hh.trans ((IsScalarTower.algebraMap_apply K[X] (RatFunc K) W X).trans
      (congrArg (algebraMap (RatFunc K) W) RatFunc.algebraMap_X))
  have hneg : E (algebraMap R F (originalAirySecondInfinityLocalT n a)) =
      algebraMap (RatFunc K) W RatFunc.X⁻¹ := originalAiryFullInfinityLocalFieldEquiv_T n a
  have hrat : algebraMap (RatFunc K) W RatFunc.X⁻¹ *
      algebraMap (RatFunc K) W RatFunc.X = 1 :=
    (map_mul (algebraMap (RatFunc K) W) RatFunc.X⁻¹ RatFunc.X).symm.trans
      ((congrArg (algebraMap (RatFunc K) W) (inv_mul_cancel₀ RatFunc.X_ne_zero)).trans
        (map_one (algebraMap (RatFunc K) W)))
  apply E.injective
  exact (map_mul E.toRingHom _ _).trans
    ((congrArg₂ (fun z w : W => z * w) hneg hpos).trans
      (hrat.trans (map_one E.toRingHom).symm))

theorem originalAiryInfinityGenericMap_cover (n : ℕ) (a : K) :
    originalAiryInfinityGenericMap n a ≫ originalAiryNormalGlobalCoverMap n a =
      Spec.map (CommRingCat.ofHom
        ((algebraMap (OriginalAirySecondInfinityLocalRing K n a)
          (FractionRing (OriginalAirySecondInfinityLocalRing K n a))).comp
          (originalAiryInfinityInverseCoordinate n a))) ≫ OriginalAiryReciprocalBase.affine := by
  let R := OriginalAirySecondInfinityLocalRing K n a
  let F := FractionRing R
  let m := algebraMap R F
  let α : K[X] →+* F := (originalAiryInfinityAffineFieldHom n a).comp
    (algebraMap K[X] (OriginalAiryAffineAlgebra n a))
  let β : K[X] →+* F := m.comp (originalAiryInfinityInverseCoordinate n a)
  let i := OriginalAiryReciprocalBase.laurentCoordinate (K := K)
  let j := OriginalAiryReciprocalBase.oppositeCoordinate (K := K)
  have hprod : β X * α X = 1 := by
    change m ((X : K[X]).eval₂ (algebraMap K R) (originalAirySecondInfinityLocalT n a)) * α X = 1
    rw [Polynomial.eval₂_X]
    exact originalAiryInfinityCoordinate_product n a
  have hz : α X ≠ 0 := by
    intro hz
    have he : (0 : F) = 1 := by simpa only [hz, mul_zero] using hprod
    exact zero_ne_one he
  letI := i.toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  letI : IsLocalization.Away (X : K[X]) K[T;T⁻¹] :=
    OriginalAiryReciprocalBase.laurentCoordinate_localization
  let γ : K[T;T⁻¹] →+* F := IsLocalization.Away.lift X (isUnit_iff_ne_zero.mpr hz)
  have hγ : γ.comp i = α := IsLocalization.Away.lift_comp _ _
  have hγj : γ.comp j = β := by
    apply Polynomial.ringHom_ext
    · intro c
      have hc := congrArg γ (RingHom.congr_fun
        OriginalAiryReciprocalBase.coordinate_constants c)
      have hα : α (C c) = m (algebraMap K R c) := by
        change originalAiryInfinityAffineFieldHom n a
          (algebraMap K[X] (OriginalAiryAffineAlgebra n a) (C c)) = _
        exact originalAiryInfinityAffineFieldHom_constant n a c
      have hβ : β (C c) = m (algebraMap K R c) := by
        change m ((C c : K[X]).eval₂ (algebraMap K R) (originalAirySecondInfinityLocalT n a)) = _
        rw [Polynomial.eval₂_C]
      exact hc.trans ((RingHom.congr_fun hγ (C c)).trans (hα.trans hβ.symm))
    · have hp := congrArg γ OriginalAiryReciprocalBase.coordinate_product
      rw [map_mul, map_one] at hp
      have hγX : γ (i X) = α X := RingHom.congr_fun hγ X
      have hh : γ (j X) * α X = 1 := by
        change γ (j X) * γ (i X) = 1 at hp
        exact (congrArg (fun z : F => γ (j X) * z) hγX).symm.trans hp
      exact mul_right_cancel₀ hz (hh.trans hprod.symm)
  have hglue := congrArg (fun q => Spec.map (CommRingCat.ofHom γ) ≫ q)
    (pushout.condition (f := OriginalAiryReciprocalBase.negative (K := K))
      (g := OriginalAiryReciprocalBase.positive))
  have hcatj : CommRingCat.ofHom j ≫ CommRingCat.ofHom γ = CommRingCat.ofHom β :=
    congrArg (fun f : K[X] →+* F => CommRingCat.ofHom f) hγj
  have hcati : CommRingCat.ofHom i ≫ CommRingCat.ofHom γ = CommRingCat.ofHom α :=
    congrArg (fun f : K[X] →+* F => CommRingCat.ofHom f) hγ
  have hsβ : Spec.map (CommRingCat.ofHom γ) ≫ OriginalAiryReciprocalBase.negative =
      Spec.map (CommRingCat.ofHom β) :=
    (Spec.map_comp (CommRingCat.ofHom j) (CommRingCat.ofHom γ)).symm.trans
      (congrArg Spec.map hcatj)
  have hsα : Spec.map (CommRingCat.ofHom γ) ≫ OriginalAiryReciprocalBase.positive =
      Spec.map (CommRingCat.ofHom α) :=
    (Spec.map_comp (CommRingCat.ofHom i) (CommRingCat.ofHom γ)).symm.trans
      (congrArg Spec.map hcati)
  have hbase : Spec.map (CommRingCat.ofHom β) ≫ OriginalAiryReciprocalBase.affine =
      Spec.map (CommRingCat.ofHom α) ≫ OriginalAiryReciprocalBase.infinity :=
    (congrArg (fun z => z ≫ OriginalAiryReciprocalBase.affine) hsβ.symm).trans
      ((Category.assoc _ _ _).trans
        (hglue.trans ((Category.assoc _ _ _).symm.trans
          (congrArg (fun z => z ≫ OriginalAiryReciprocalBase.infinity) hsα))))
  have hc : originalAiryNormalAffineToGlobal n a ≫ originalAiryNormalGlobalCoverMap n a =
      originalAiryAffineCoverMap n a ≫ OriginalAiryReciprocalBase.infinity := by
    unfold originalAiryNormalAffineToGlobal originalAiryNormalGlobalCoverMap
    exact pushout.inr_desc _ _ _
  change (Spec.map (CommRingCat.ofHom (originalAiryInfinityAffineFieldHom n a)) ≫
    originalAiryNormalAffineToGlobal n a) ≫ originalAiryNormalGlobalCoverMap n a = _
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun z : originalAiryAffineScheme n a ⟶ OriginalAiryReciprocalBase.base =>
    Spec.map (CommRingCat.ofHom (originalAiryInfinityAffineFieldHom n a)) ≫ z) hc).trans ?_
  change Spec.map (CommRingCat.ofHom (originalAiryInfinityAffineFieldHom n a)) ≫
    (Spec.map (CommRingCat.ofHom (algebraMap K[X] (OriginalAiryAffineAlgebra n a))) ≫
      OriginalAiryReciprocalBase.infinity) = _
  refine (Category.assoc _ _ _).symm.trans ?_
  have hspec : Spec.map (CommRingCat.ofHom (originalAiryInfinityAffineFieldHom n a)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K[X] (OriginalAiryAffineAlgebra n a))) =
      Spec.map (CommRingCat.ofHom α) :=
    (Spec.map_comp (CommRingCat.ofHom (algebraMap K[X] (OriginalAiryAffineAlgebra n a)))
      (CommRingCat.ofHom (originalAiryInfinityAffineFieldHom n a))).symm
  exact (congrArg (fun z => z ≫ OriginalAiryReciprocalBase.infinity) hspec).trans hbase.symm

theorem originalAirySecondInfinityLocalT_value (n : ℕ) (a : K) :
    IsDiscreteValuationRing.addVal (OriginalAirySecondInfinityLocalRing K n a)
      (originalAirySecondInfinityLocalT n a) = 4 := by
  let R₁ := OriginalAiryFirstInfinityLocalRing K n
  let R₂ := OriginalAirySecondInfinityLocalRing K n a
  let A := OriginalAirySecondInfinityAlgebra K n a
  let m := algebraMap R₁ R₂
  let q := m (originalAiryFirstInfinityLocalQ (K := K) n)
  have hq : IsUnit q := (originalAiryFirstInfinityFactor_unit (K := K) n).map m
  have hqv : IsDiscreteValuationRing.addVal R₂ q = 0 :=
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hq
  have hu : m (originalAiryFirstInfinityLocalU n) = originalAirySecondInfinityLocalU n a :=
    IsScalarTower.algebraMap_apply R₁ A R₂ (originalAiryFirstInfinityLocalU n)
  have hf : originalAirySecondInfinityLocalU n a ^ 2 =
      originalAirySecondInfinityLocalT n a * q := by
    have hh := congrArg m (originalAiryFirstInfinityLocal_factorization (K := K) n)
    have hqdef : algebraMap (OriginalAiryFirstInfinityAlgebra K n) R₁
        (originalAiryFirstInfinityFactor n) = originalAiryFirstInfinityLocalQ n := rfl
    have htdef : m (originalAiryFirstInfinityLocalT n) = originalAirySecondInfinityLocalT n a := rfl
    simp only [map_pow, map_mul, hu] at hh
    exact hh.trans (congrArg₂ (fun z w : R₂ => z * w) htdef (congrArg m hqdef))
  have hv := congrArg (IsDiscreteValuationRing.addVal R₂) hf
  rw [IsDiscreteValuationRing.addVal_pow, originalAirySecondInfinityLocalU_value,
    IsDiscreteValuationRing.addVal_mul, hqv, add_zero] at hv
  norm_num at hv
  exact hv.symm

def originalAiryInfinityProperCentre (n : ℕ) (a : K) :
    Spec (.of (OriginalAirySecondInfinityLocalRing K n a)) ⟶ originalAiryNormalGlobalScheme n a :=
  Classical.choose (originalAiryInfinityProperCentre_existsUnique (K := K) n a)

theorem originalAiryInfinityProperCentre_generic (n : ℕ) (a : K) :
    Spec.map (CommRingCat.ofHom
      (algebraMap (OriginalAirySecondInfinityLocalRing K n a)
        (FractionRing (OriginalAirySecondInfinityLocalRing K n a)))) ≫
      originalAiryInfinityProperCentre n a = originalAiryInfinityGenericMap n a :=
  (Classical.choose_spec (originalAiryInfinityProperCentre_existsUnique (K := K) n a)).1.1

theorem originalAiryInfinityProperCentre_structure (n : ℕ) (a : K) :
    originalAiryInfinityProperCentre n a ≫ originalAiryNormalGlobalStructureMap n a =
      Spec.map (CommRingCat.ofHom (algebraMap K (OriginalAirySecondInfinityLocalRing K n a))) :=
  (Classical.choose_spec (originalAiryInfinityProperCentre_existsUnique (K := K) n a)).1.2

theorem originalAiryInfinityProperCentre_cover (n : ℕ) (a : K) :
    originalAiryInfinityProperCentre n a ≫ originalAiryNormalGlobalCoverMap n a =
      Spec.map (CommRingCat.ofHom (originalAiryInfinityInverseCoordinate n a)) ≫
        OriginalAiryReciprocalBase.affine := by
  let R := OriginalAirySecondInfinityLocalRing K n a
  let F := FractionRing R
  let s := OriginalAiryReciprocalBase.structureMap (K := K)
  let b : Spec (.of R) ⟶ OriginalAiryReciprocalBase.base :=
    Spec.map (CommRingCat.ofHom (originalAiryInfinityInverseCoordinate n a)) ≫
      OriginalAiryReciprocalBase.affine
  have hb : b ≫ s = Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
    dsimp only [b]
    rw [Category.assoc, OriginalAiryReciprocalBase.affine_structure]
    change Spec.map (CommRingCat.ofHom (originalAiryInfinityInverseCoordinate n a)) ≫
      Spec.map (CommRingCat.ofHom (C : K →+* K[X])) = _
    rw [← Spec.map_comp]
    apply congrArg (fun f : K →+* R => Spec.map (CommRingCat.ofHom f))
    apply RingHom.ext
    intro c
    change (C c : K[X]).eval₂ (algebraMap K R) (originalAirySecondInfinityLocalT n a) = _
    exact Polynomial.eval₂_C (algebraMap K R) (originalAirySecondInfinityLocalT n a)
  have hi : Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫ b =
      originalAiryInfinityGenericMap n a ≫ originalAiryNormalGlobalCoverMap n a := by
    change Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫
      (Spec.map (CommRingCat.ofHom (originalAiryInfinityInverseCoordinate n a)) ≫
        OriginalAiryReciprocalBase.affine) = _
    rw [← Category.assoc, ← Spec.map_comp]
    exact (originalAiryInfinityGenericMap_cover n a).symm
  have hc : (originalAiryInfinityGenericMap n a ≫ originalAiryNormalGlobalCoverMap n a) ≫ s =
      Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
    rw [← hi, Category.assoc, hb]
  let square : ValuativeCommSq s := {
    R := R
    K := F
    i₁ := originalAiryInfinityGenericMap n a ≫ originalAiryNormalGlobalCoverMap n a
    i₂ := Spec.map (CommRingCat.ofHom (algebraMap K R))
    commSq := ⟨hc⟩
  }
  letI : Subsingleton square.commSq.LiftStruct := IsSeparated.valuativeCriterion s square
  have hg : Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫
      (originalAiryInfinityProperCentre n a ≫ originalAiryNormalGlobalCoverMap n a) =
      originalAiryInfinityGenericMap n a ≫ originalAiryNormalGlobalCoverMap n a := by
    rw [← Category.assoc, originalAiryInfinityProperCentre_generic]
  have hs : (originalAiryInfinityProperCentre n a ≫ originalAiryNormalGlobalCoverMap n a) ≫ s =
      Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
    rw [Category.assoc]
    exact originalAiryInfinityProperCentre_structure n a
  have he : (⟨originalAiryInfinityProperCentre n a ≫ originalAiryNormalGlobalCoverMap n a,
      hg, hs⟩ : square.commSq.LiftStruct) = ⟨b, hi, hb⟩ := Subsingleton.elim _ _
  exact congrArg (fun l : square.commSq.LiftStruct => l.l) he

def originalAiryBaseInfinityCoordinatePoint : PrimeSpectrum K[X] := by
  have hs : Function.Surjective (Polynomial.evalRingHom (0 : K)) := by
    intro c
    exact ⟨C c, Polynomial.eval_C⟩
  exact ⟨RingHom.ker (Polynomial.evalRingHom (0 : K)),
    (RingHom.ker_isMaximal_of_surjective _ hs).isPrime⟩

def originalAiryBaseInfinityPoint : OriginalAiryReciprocalBase.base (K := K) :=
  OriginalAiryReciprocalBase.affine originalAiryBaseInfinityCoordinatePoint

theorem originalAiryInfinityProperCentre_closedPoint (n : ℕ) (a : K) :
    originalAiryNormalGlobalCoverMap n a
      (originalAiryInfinityProperCentre n a
        (IsLocalRing.closedPoint (OriginalAirySecondInfinityLocalRing K n a))) =
      originalAiryBaseInfinityPoint (K := K) := by
  let R := OriginalAirySecondInfinityLocalRing K n a
  let p : PrimeSpectrum K[X] :=
    Spec.map (CommRingCat.ofHom (originalAiryInfinityInverseCoordinate n a))
      (IsLocalRing.closedPoint R)
  have ht : ¬IsUnit (originalAirySecondInfinityLocalT (K := K) n a) := by
    intro hu
    have hz := IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu
    rw [originalAirySecondInfinityLocalT_value] at hz
    norm_num at hz
  have hpX : (X : K[X]) ∈ p.asIdeal := by
    change (X : K[X]).eval₂ (algebraMap K R) (originalAirySecondInfinityLocalT n a) ∈
      IsLocalRing.maximalIdeal R
    rw [Polynomial.eval₂_X]
    exact (IsLocalRing.mem_maximalIdeal _).mpr ht
  have hle : RingHom.ker (Polynomial.evalRingHom (0 : K)) ≤ p.asIdeal := by
    rw [Polynomial.ker_evalRingHom, Polynomial.C_0, sub_zero]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpX)
  have hs : Function.Surjective (Polynomial.evalRingHom (0 : K)) := by
    intro c
    exact ⟨C c, Polynomial.eval_C⟩
  have he : RingHom.ker (Polynomial.evalRingHom (0 : K)) = p.asIdeal :=
    (RingHom.ker_isMaximal_of_surjective _ hs).eq_of_le p.isPrime.ne_top hle
  have hp : p = originalAiryBaseInfinityCoordinatePoint (K := K) := PrimeSpectrum.ext he.symm
  have hg := congrArg (fun f : Spec (.of R) ⟶ OriginalAiryReciprocalBase.base =>
      f (IsLocalRing.closedPoint R)) (originalAiryInfinityProperCentre_cover n a)
  have hg' : originalAiryNormalGlobalCoverMap n a
      (originalAiryInfinityProperCentre n a (IsLocalRing.closedPoint R)) =
      OriginalAiryReciprocalBase.affine p := by
    simpa only [Scheme.Hom.comp_apply] using hg
  exact hg'.trans (congrArg OriginalAiryReciprocalBase.affine hp)

end Suzuki
