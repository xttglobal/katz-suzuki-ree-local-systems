/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryFullInfinityFunctionField
import Ladic.OriginalSuzukiAiryNormalFiniteProperGlobalCover
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! The second infinity DVR has a centre on the same original normal proper
Airy curve. The generic map is constructed from its proved full Witt
function-field correspondence, with constant coefficients retained. A centre
is not yet an identification of its stalk with this DVR. -/
noncomputable section
namespace Suzuki
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

theorem originalAiryFirstLocalFunctionFieldEquiv_constant (n : ℕ) (c : K) :
    originalAiryFirstLocalFunctionFieldEquiv n
      (algebraMap K (OriginalAiryFirstLocalField K n) c) =
      algebraMap K (OriginalAiryFirstASField K n) c := by
  have hh := originalAiryFirstLocalFunctionFieldEquiv_chart n
    (algebraMap K (OriginalAiryFirstInfinityAlgebra K n) c)
  simpa only [← IsScalarTower.algebraMap_apply, AlgHom.commutes] using hh

theorem originalAiryFullInfinityFunctionFieldEquiv_constant (n : ℕ) (a c : K) :
    originalAiryFullInfinityFunctionFieldEquiv n a
      (algebraMap K (FractionRing (OriginalAirySecondInfinityAlgebra K n a)) c) =
      algebraMap K (WittAlgebra (originalAiryGenericWittPhase n a)) c := by
  let R := OriginalAiryFirstInfinityLocalRing K n
  let F := OriginalAiryFirstLocalField K n
  let A := OriginalAirySecondInfinityAlgebra K n a
  let P := originalAirySecondInfinityFractionParameter n a
  let Q := originalAiryFixedShiftedParameter n a
  let T₁ : FractionRing A ≃+* ASAlgebra Q :=
    (originalAirySecondInfinityFunctionFieldEquiv n a).trans
      (originalAirySecondInfinityToFixedPresentation n a)
  let T₂ : WittAlgebra (originalAiryGenericWittPhase n a) ≃+* ASAlgebra Q :=
    (originalAiryGenericShiftedPresentation n a).toRingEquiv.trans
      (originalAiryOriginalShiftedToFixedPresentation n a)
  have hfrac : originalAirySecondInfinityFunctionFieldEquiv n a
      (algebraMap K (FractionRing A) c) =
      algebraMap F (ASAlgebra P) (algebraMap R F (algebraMap K R c)) := by
    have hh := (IsFractionRing.lift_algebraMap (K := FractionRing A)
      (g := originalAirySecondInfinityFieldMap n a)
      (originalAirySecondInfinityFieldMap_injective n a)
      (algebraMap R A (algebraMap K R c))).trans
        (originalAirySecondInfinityFieldMap_base n a (algebraMap K R c))
    have hconstant : algebraMap K (FractionRing A) c =
        algebraMap A (FractionRing A) (algebraMap R A (algebraMap K R c)) :=
      (IsScalarTower.algebraMap_apply K R (FractionRing A) c).trans
        (IsScalarTower.algebraMap_apply R A (FractionRing A) (algebraMap K R c))
    exact (congrArg (originalAirySecondInfinityFunctionFieldEquiv n a) hconstant).trans hh
  have h₁ : T₁ (algebraMap K (FractionRing A) c) = algebraMap K (ASAlgebra Q) c := by
    change originalAirySecondInfinityToFixedPresentation n a
      (originalAirySecondInfinityFunctionFieldEquiv n a (algebraMap K (FractionRing A) c)) = _
    rw [hfrac]
    have hh : originalAirySecondInfinityToFixedPresentation n a
        (algebraMap F (ASAlgebra P) (algebraMap R F (algebraMap K R c))) =
        algebraMap (OriginalAiryFirstASField K n) (ASAlgebra Q)
          (originalAiryFirstLocalFunctionFieldEquiv n (algebraMap R F (algebraMap K R c))) := by
      unfold originalAirySecondInfinityToFixedPresentation
      rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.coe_mapRingEquiv,
        AdjoinRoot.map_of, ← AdjoinRoot.algebraMap_eq]
      rfl
    have hKF : algebraMap R F (algebraMap K R c) = algebraMap K F c :=
      (IsScalarTower.algebraMap_apply K R F c).symm
    rw [hKF, originalAiryFirstLocalFunctionFieldEquiv_constant] at hh
    exact hh.trans (IsScalarTower.algebraMap_apply K (OriginalAiryFirstASField K n)
      (ASAlgebra Q) c).symm
  have h₂ : T₂ (algebraMap K (WittAlgebra (originalAiryGenericWittPhase n a)) c) =
      algebraMap K (ASAlgebra Q) c := by
    let B := OriginalAiryGenericFirstStage K n a
    let S := originalAiryGenericShiftedParameter n a
    have hshift : originalAiryGenericShiftedPresentation n a
        (algebraMap K (WittAlgebra (originalAiryGenericWittPhase n a)) c) =
        algebraMap B (ASAlgebra S) (algebraMap K B c) := by
      calc
        _ = originalAiryGenericShiftedPresentation n a
            (algebraMap B (WittAlgebra (originalAiryGenericWittPhase n a))
              (algebraMap K B c)) := congrArg (originalAiryGenericShiftedPresentation n a)
                (IsScalarTower.algebraMap_apply K B
                  (WittAlgebra (originalAiryGenericWittPhase n a)) c)
        _ = _ := (originalAiryGenericShiftedPresentation n a).commutes (algebraMap K B c)
    change originalAiryOriginalShiftedToFixedPresentation n a
      (originalAiryGenericShiftedPresentation n a (algebraMap K _ c)) = _
    rw [hshift]
    have hh : originalAiryOriginalShiftedToFixedPresentation n a
        (algebraMap B (ASAlgebra S) (algebraMap K B c)) =
        algebraMap (OriginalAiryFirstASField K n) (ASAlgebra Q)
          (originalAiryActualFirstStageEquiv n a (algebraMap K B c)) := by
      unfold originalAiryOriginalShiftedToFixedPresentation
      rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.coe_mapRingEquiv,
        AdjoinRoot.map_of, ← AdjoinRoot.algebraMap_eq]
      rfl
    have hbase : originalAiryActualFirstStageEquiv n a (algebraMap K B c) =
        algebraMap K (OriginalAiryFirstASField K n) c := by
      calc
        _ = originalAiryActualFirstStageEquiv n a
            (algebraMap (RatFunc K) B (algebraMap K (RatFunc K) c)) :=
              congrArg (originalAiryActualFirstStageEquiv n a)
                (IsScalarTower.algebraMap_apply K (RatFunc K) B c)
        _ = algebraMap (RatFunc K) (OriginalAiryFirstASField K n)
            (algebraMap K (RatFunc K) c) :=
              (originalAiryActualFirstStageEquiv n a).commutes (algebraMap K (RatFunc K) c)
        _ = _ := (IsScalarTower.algebraMap_apply K (RatFunc K)
          (OriginalAiryFirstASField K n) c).symm
    exact hh.trans ((congrArg (algebraMap (OriginalAiryFirstASField K n) (ASAlgebra Q))
      hbase).trans (IsScalarTower.algebraMap_apply K (OriginalAiryFirstASField K n)
        (ASAlgebra Q) c).symm)
  change T₂.symm (T₁ (algebraMap K (FractionRing A) c)) = _
  apply T₂.injective
  exact (T₂.apply_symm_apply _).trans (h₁.trans h₂.symm)

theorem originalAiryFullInfinityLocalFieldEquiv_constant (n : ℕ) (a c : K) :
    originalAiryFullInfinityLocalFieldEquiv n a
      (algebraMap K (FractionRing (OriginalAirySecondInfinityLocalRing K n a)) c) =
      algebraMap K (WittAlgebra (originalAiryGenericWittPhase n a)) c := by
  let A := OriginalAirySecondInfinityAlgebra K n a
  let R := OriginalAirySecondInfinityLocalRing K n a
  let E : FractionRing R ≃ₐ[R] FractionRing A := FractionRing.algEquiv R (FractionRing A)
  letI : IsScalarTower K R (FractionRing A) := IsScalarTower.of_algebraMap_eq fun d =>
    (IsScalarTower.algebraMap_apply K A (FractionRing A) d).trans
      ((IsScalarTower.algebraMap_apply A R (FractionRing A) (algebraMap K A d)).trans
        (congrArg (algebraMap R (FractionRing A))
          (IsScalarTower.algebraMap_apply K A R d).symm))
  have he : E (algebraMap K (FractionRing R) c) = algebraMap K (FractionRing A) c := by
    calc
      _ = E (algebraMap R (FractionRing R) (algebraMap K R c)) :=
        congrArg E (IsScalarTower.algebraMap_apply K R (FractionRing R) c)
      _ = algebraMap R (FractionRing A) (algebraMap K R c) := E.commutes (algebraMap K R c)
      _ = _ := (IsScalarTower.algebraMap_apply K R (FractionRing A) c).symm
  change originalAiryFullInfinityFunctionFieldEquiv n a (E (algebraMap K (FractionRing R) c)) = _
  exact (congrArg (originalAiryFullInfinityFunctionFieldEquiv n a) he).trans
    (originalAiryFullInfinityFunctionFieldEquiv_constant n a c)

def originalAiryInfinityAffineFieldHom (n : ℕ) (a : K) :
    OriginalAiryAffineAlgebra n a →+* FractionRing (OriginalAirySecondInfinityLocalRing K n a) :=
  (originalAiryFullInfinityLocalFieldEquiv n a).symm.toRingHom.comp
    (wittBaseChangeHom (B := RatFunc K) (actualAiryParameterPhase n a)).toRingHom

theorem originalAiryInfinityAffineFieldHom_constant (n : ℕ) (a c : K) :
    originalAiryInfinityAffineFieldHom n a
      (algebraMap K (OriginalAiryAffineAlgebra n a) c) =
      algebraMap K (FractionRing (OriginalAirySecondInfinityLocalRing K n a)) c := by
  let E := originalAiryFullInfinityLocalFieldEquiv n a
  apply E.injective
  change E (E.symm ((wittBaseChangeHom (B := RatFunc K) (actualAiryParameterPhase n a))
    (algebraMap K (OriginalAiryAffineAlgebra n a) c))) = _
  rw [E.apply_symm_apply]
  have hh := (wittBaseChangeHom (B := RatFunc K) (actualAiryParameterPhase n a)).commutes (C c)
  have hb : (wittBaseChangeHom (B := RatFunc K) (actualAiryParameterPhase n a))
      (algebraMap K (OriginalAiryAffineAlgebra n a) c) =
      algebraMap K (WittAlgebra (originalAiryGenericWittPhase n a)) c := by
    have hsource : algebraMap K (OriginalAiryAffineAlgebra n a) c =
        algebraMap K[X] (OriginalAiryAffineAlgebra n a) (C c) :=
      IsScalarTower.algebraMap_apply K K[X] (OriginalAiryAffineAlgebra n a) c
    have htarget : algebraMap K[X] (WittAlgebra (originalAiryGenericWittPhase n a)) (C c) =
        algebraMap K (WittAlgebra (originalAiryGenericWittPhase n a)) c :=
      (IsScalarTower.algebraMap_apply K K[X]
        (WittAlgebra (originalAiryGenericWittPhase n a)) c).symm
    exact (congrArg (wittBaseChangeHom (B := RatFunc K) (actualAiryParameterPhase n a))
      hsource).trans (hh.trans htarget)
  exact hb.trans (originalAiryFullInfinityLocalFieldEquiv_constant n a c).symm

def originalAiryInfinityGenericMap (n : ℕ) (a : K) :
    Spec (.of (FractionRing (OriginalAirySecondInfinityLocalRing K n a))) ⟶
      originalAiryNormalGlobalScheme n a :=
  Spec.map (CommRingCat.ofHom (originalAiryInfinityAffineFieldHom n a)) ≫
    originalAiryNormalAffineToGlobal n a

theorem originalAiryInfinityGenericMap_structure (n : ℕ) (a : K) :
    originalAiryInfinityGenericMap n a ≫ originalAiryNormalGlobalStructureMap n a =
      Spec.map (CommRingCat.ofHom
        (algebraMap K (FractionRing (OriginalAirySecondInfinityLocalRing K n a)))) := by
  have hcover : originalAiryNormalAffineToGlobal n a ≫ originalAiryNormalGlobalCoverMap n a =
      originalAiryAffineCoverMap n a ≫ OriginalAiryReciprocalBase.infinity := by
    exact pushout.inr_desc _ _ _
  have hchart : originalAiryNormalAffineToGlobal n a ≫ originalAiryNormalGlobalStructureMap n a =
      originalAiryAffineCoverMap n a ≫ OriginalAiryReciprocalBase.constants := by
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ OriginalAiryReciprocalBase.structureMap) hcover).trans
        ((Category.assoc _ _ _).trans
          (congrArg (fun z => originalAiryAffineCoverMap n a ≫ z)
            OriginalAiryReciprocalBase.infinity_structure)))
  change (Spec.map (CommRingCat.ofHom (originalAiryInfinityAffineFieldHom n a)) ≫
    originalAiryNormalAffineToGlobal n a) ≫ originalAiryNormalGlobalStructureMap n a = _
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun z : originalAiryAffineScheme n a ⟶ Spec (.of K) =>
    Spec.map (CommRingCat.ofHom (originalAiryInfinityAffineFieldHom n a)) ≫ z) hchart).trans ?_
  change Spec.map (CommRingCat.ofHom (originalAiryInfinityAffineFieldHom n a)) ≫
    (Spec.map (CommRingCat.ofHom (algebraMap K[X] (OriginalAiryAffineAlgebra n a))) ≫
      Spec.map (CommRingCat.ofHom (C : K →+* K[X]))) = _
  rw [← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change originalAiryInfinityAffineFieldHom n a
    (algebraMap K[X] (OriginalAiryAffineAlgebra n a) (C c)) = _
  exact originalAiryInfinityAffineFieldHom_constant n a c

theorem originalAiryInfinityProperCentre_existsUnique (n : ℕ) (a : K) :
    ∃! g : Spec (.of (OriginalAirySecondInfinityLocalRing K n a)) ⟶ originalAiryNormalGlobalScheme n a,
      Spec.map (CommRingCat.ofHom
        (algebraMap (OriginalAirySecondInfinityLocalRing K n a)
          (FractionRing (OriginalAirySecondInfinityLocalRing K n a)))) ≫ g =
            originalAiryInfinityGenericMap n a ∧
      g ≫ originalAiryNormalGlobalStructureMap n a =
        Spec.map (CommRingCat.ofHom (algebraMap K (OriginalAirySecondInfinityLocalRing K n a))) := by
  let R := OriginalAirySecondInfinityLocalRing K n a
  let F := FractionRing R
  let s := originalAiryNormalGlobalStructureMap n a
  have hproper : ValuativeCriterion.Existence s := by
    have h : UniversallyClosed s := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  have hbase : Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K R)) =
      Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
    rw [← Spec.map_comp]
    exact congrArg (fun f : K →+* F => Spec.map (CommRingCat.ofHom f))
      (IsScalarTower.algebraMap_eq K R F).symm
  let square : ValuativeCommSq s := {
    R := R
    K := F
    i₁ := originalAiryInfinityGenericMap n a
    i₂ := Spec.map (CommRingCat.ofHom (algebraMap K R))
    commSq := ⟨(originalAiryInfinityGenericMap_structure n a).trans hbase.symm⟩
  }
  letI : square.commSq.HasLift := hproper square
  letI : Subsingleton square.commSq.LiftStruct := IsSeparated.valuativeCriterion s square
  refine ⟨square.commSq.lift, ⟨square.commSq.fac_left, square.commSq.fac_right⟩, ?_⟩
  intro g hg
  have hl : (⟨g, hg.1, hg.2⟩ : square.commSq.LiftStruct) =
      ⟨square.commSq.lift, square.commSq.fac_left, square.commSq.fac_right⟩ :=
    Subsingleton.elim _ _
  exact congrArg (fun l : square.commSq.LiftStruct => l.l) hl

end Suzuki
