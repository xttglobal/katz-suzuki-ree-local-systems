/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalConstantsScheme
public import Ladic.SchemeBinaryIntersectionPullback
public import Ladic.SchemeSeparatedCharts

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem baseCharts_pullback (n : ℕ) :
    IsPullback (overlapBaseToAffine n) (overlapBaseToInfinity n)
      (affineBaseToGlued n) (infinityBaseToGlued n) :=
  Ladic.binaryGluing_isPullback _ _

def basePairing (n : ℕ) : overlapBaseScheme n ⟶
    pullback (affineBaseConstants n) (infinityBaseConstants n) :=
  Spec.map (CommRingCat.ofHom
    (Ladic.RationalChartOverlap.tensorToOverlap (LaurentTower.Constants n)).toRingHom) ≫
      (pullbackSpecIso (LaurentTower.Constants n) (PolynomialBase n) (infinityBase n)).inv

theorem basePairing_fst (n : ℕ) : basePairing n ≫ pullback.fst _ _ = overlapBaseToAffine n := by
  change (Spec.map (CommRingCat.ofHom
    (Ladic.RationalChartOverlap.tensorToOverlap (LaurentTower.Constants n)).toRingHom) ≫
      (pullbackSpecIso (LaurentTower.Constants n) (PolynomialBase n) (infinityBase n)).inv) ≫
        pullback.fst _ _ = Spec.map (CommRingCat.ofHom
          (algebraMap (PolynomialBase n) (overlapBase n)))
  rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change (Ladic.RationalChartOverlap.tensorToOverlap (LaurentTower.Constants n))
    (TensorProduct.tmul _ x 1) = _
  rw [Ladic.RationalChartOverlap.tensorToOverlap, Algebra.TensorProduct.lift_tmul,
    map_one, mul_one]
  rfl

theorem basePairing_snd (n : ℕ) : basePairing n ≫ pullback.snd _ _ = overlapBaseToInfinity n := by
  change (Spec.map (CommRingCat.ofHom
    (Ladic.RationalChartOverlap.tensorToOverlap (LaurentTower.Constants n)).toRingHom) ≫
      (pullbackSpecIso (LaurentTower.Constants n) (PolynomialBase n) (infinityBase n)).inv) ≫
        pullback.snd _ _ = Spec.map (CommRingCat.ofHom
          (algebraMap (infinityBase n) (overlapBase n)))
  rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change (Ladic.RationalChartOverlap.tensorToOverlap (LaurentTower.Constants n))
    (TensorProduct.tmul _ 1 x) = _
  rw [Ladic.RationalChartOverlap.tensorToOverlap, Algebra.TensorProduct.lift_tmul,
    map_one, one_mul]
  rfl

instance basePairing_closed (n : ℕ) : IsClosedImmersion (basePairing n) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (Ladic.RationalChartOverlap.tensorToOverlap (LaurentTower.Constants n)).toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _
      (Ladic.RationalChartOverlap.tensorToOverlap_surjective (LaurentTower.Constants n))
  exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _
    (pullbackSpecIso (LaurentTower.Constants n) (PolynomialBase n) (infinityBase n)).inv).mpr this

theorem baseMixedChart_closed (n : ℕ) : IsClosedImmersion
    (pullback.mapDesc (affineBaseToGlued n) (infinityBaseToGlued n) (baseStructure n)) := by
  let e := pullback.congrHom (affineBase_structure n) (infinityBase_structure n)
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    (baseCharts_pullback n).isoPullback.hom _).mp
  apply (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ e.hom).mp
  have h : (baseCharts_pullback n).isoPullback.hom ≫
      pullback.mapDesc (affineBaseToGlued n) (infinityBaseToGlued n) (baseStructure n) ≫
        e.hom = basePairing n := by
    apply pullback.hom_ext
    · simp [e, basePairing_fst, pullback.mapDesc, pullback.map, pullback.lift_fst]
    · simp [e, basePairing_snd, pullback.mapDesc, pullback.map, pullback.lift_snd]
  simpa only [Category.assoc, h] using basePairing_closed n

instance baseStructure_separated (n : ℕ) : IsSeparated (baseStructure n) := by
  letI : IsSeparated (affineBaseToGlued n ≫ baseStructure n) := by
    rw [affineBase_structure]
    exact inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom
      (algebraMap (LaurentTower.Constants n) (PolynomialBase n)))))
  letI : IsSeparated (infinityBaseToGlued n ≫ baseStructure n) := by
    rw [infinityBase_structure]
    exact inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom
      (algebraMap (LaurentTower.Constants n) (infinityBase n)))))
  exact Ladic.separated_of_binaryCover (affineBaseToGlued n) (infinityBaseToGlued n)
    (gluedBaseScheme_covered n) (baseStructure n) (baseMixedChart_closed n)

instance equationStructure_separated (n : ℕ) : IsSeparated (equationStructure n) :=
  inferInstanceAs (IsSeparated (gluedCoverMap n ≫ baseStructure n))

end Ree.RationalEquationField
