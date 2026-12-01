/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OtherMarkedNativeUpperDifferent
public import Ree.MarkedDifferentPermutationComparison
public import Ree.MarkedConjugateRamification

/-! Exact intermediate wild different at the image of every other marked
conjugate. The comparison uses the tower, original scheme index and
proved full/upper lengths. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def intermediateWildDifferentExponent (n : ℕ) : ℕ :=
  q n ^ 3 + q n ^ 2 + 2 * q n + 3 * h n * (q n + 1)

theorem intermediateWildDifferentExponent_tower_relation (n : ℕ) :
    markedDifferentExponent n = (q n - 2) + (q n - 1) * intermediateWildDifferentExponent n := by
  have hq2 : 2 ≤ q n := by have hq := q_gt_one n; omega
  have ha : (a n : ℚ) = (q n : ℚ) + 3 * h n + 1 := by
    simp only [a, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hr := markedDifferentExponent_permutation_relation n
  rw [reeMarkedPermutationArtinSum_eq, ha] at hr
  apply Nat.cast_injective (R := ℚ)
  simp only [intermediateWildDifferentExponent, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub hq2, Nat.cast_sub (q_pos n), Nat.cast_one, Nat.cast_ofNat]
  rw [hr]
  ring

theorem intermediateWildDifferentLength_of_tower (n : ℕ) (d : ℕ∞)
    (ht : (markedDifferentExponent n : ℕ∞) = (q n - 2 : ℕ) + (q n - 1 : ℕ) * d) :
    d = (intermediateWildDifferentExponent n : ℕ∞) := by
  have hp : ((q n - 1 : ℕ) : ℕ∞) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_of_lt (q_gt_one n)).ne'
  by_cases hd : d = ⊤
  · rw [hd, ENat.mul_top hp, add_top] at ht
    exact (ENat.coe_ne_top _ ht).elim
  · lift d to ℕ using hd with k
    have hn : markedDifferentExponent n = (q n - 2) + (q n - 1) * k := by exact_mod_cast ht
    have he := Nat.add_left_cancel (hn.symm.trans (intermediateWildDifferentExponent_tower_relation n))
    exact_mod_cast Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt (q_gt_one n)) he

section Ordinary
variable (n : ℕ) (φ : reeQuotientNormalization n →+* LaurentTower.Constants n)
  (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n)
local instance : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
local instance (g : ReeMatrixGroup n) : (g⁻¹ • RingHom.ker φ).IsPrime := Ideal.IsPrime.smul g⁻¹
include ha

theorem reeMarkedOrdinaryConjugate_other_intermediate_different_length (g : ReeMatrixGroup n)
    (hg : (g : ReeBorelCosets n) ≠ ((1 : ReeMatrixGroup n) : ReeBorelCosets n)) :
    reeIntermediateDifferentIdealSheafLength n
      (gluedCoverMap n ((matrixCurveAction n g⁻¹).hom (markedPoint n))) =
        (intermediateWildDifferentExponent n : ℕ∞) := by
  let U : PrimeSpectrum (reeQuotientNormalization n) := ⟨g⁻¹ • RingHom.ker φ, inferInstance⟩
  have hn : U.asIdeal ≠ ⊥ := by
    intro he
    change g⁻¹ • RingHom.ker φ = ⊥ at he
    have hc := congrArg (fun J : Ideal (reeQuotientNormalization n) => g • J) he
    exact reeMarkedOrdinaryFullPrime_ne_bot n φ ha (by
      simpa only [smul_inv_smul, Ideal.smul_bot] using hc)
  have hp : reeQuotientNormalizationChart n U = (matrixCurveAction n g⁻¹).hom (markedPoint n) :=
    reeMarkedOrdinaryConjugate_chart_point n φ ha g
  have ht := reeNormalizationTower_actualGlobalDifferent_length n U hn
  change Ladic.localizedDifferentLength (reeQuotientPolynomialRing n) (reeQuotientNormalization n) (g⁻¹ • RingHom.ker φ) =
    Ladic.localizedDifferentLength (reeIntermediateNormalization n) (reeQuotientNormalization n) (g⁻¹ • RingHom.ker φ) +
      (Ladic.schemeStalkRamificationIndex (gluedCoverMap n) (reeQuotientNormalizationChart n U) : ℕ∞) *
        reeIntermediateDifferentIdealSheafLength n (gluedCoverMap n (reeQuotientNormalizationChart n U)) at ht
  have hf : Ladic.localizedDifferentLength (reeQuotientPolynomialRing n) (reeQuotientNormalization n) U.asIdeal =
      (markedDifferentExponent n : ℕ∞) := reeMarkedOrdinaryConjugate_full_native_different_length n φ ha g
  have hu : Ladic.localizedDifferentLength (reeIntermediateNormalization n) (reeQuotientNormalization n) U.asIdeal =
      (q n - 2 : ℕ) := reeMarkedOrdinaryConjugate_other_native_upper_length n φ ha g hg
  have hi : Ladic.schemeStalkRamificationIndex (gluedCoverMap n) (reeQuotientNormalizationChart n U) = q n - 1 :=
    (congrArg (Ladic.schemeStalkRamificationIndex (gluedCoverMap n)) hp).trans
      ((reeMarkedOrdinaryConjugate_upper_scheme_index n φ ha g).trans (if_neg hg))
  have hic : (Ladic.schemeStalkRamificationIndex (gluedCoverMap n) (reeQuotientNormalizationChart n U) : ℕ∞) =
      (q n - 1 : ℕ) := congrArg (fun k : ℕ => (k : ℕ∞)) hi
  have hd := congrArg (fun x => reeIntermediateDifferentIdealSheafLength n (gluedCoverMap n x)) hp
  exact intermediateWildDifferentLength_of_tower n _
    (hf.symm.trans (ht.trans (congrArg₂ (fun a b : ℕ∞ => a + b) hu
      (congrArg₂ (fun a b : ℕ∞ => a * b) hic hd))))

theorem reeMarkedOrdinaryConjugate_other_intermediate_scheme_different_length (g : ReeMatrixGroup n)
    (hg : (g : ReeBorelCosets n) ≠ ((1 : ReeMatrixGroup n) : ReeBorelCosets n)) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
      (gluedCoverMap n ((matrixCurveAction n g⁻¹).hom (markedPoint n))) =
        (intermediateWildDifferentExponent n : ℕ∞) :=
  ((reeIntermediateDifferentIdealSheafLength_eq_native n _).trans
    (reeIntermediateNativeDifferentLength_eq_stalk n _)).symm.trans
      (reeMarkedOrdinaryConjugate_other_intermediate_different_length n φ ha g hg)
end Ordinary

section Inverse
variable (n : ℕ) (φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n)
  (ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n)
local instance : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
local instance (g : ReeMatrixGroup n) : (g⁻¹ • RingHom.ker φ).IsPrime := Ideal.IsPrime.smul g⁻¹
include ha

theorem reeMarkedInverseConjugate_other_intermediate_different_length (g : ReeMatrixGroup n)
    (hg : (g : ReeBorelCosets n) ≠ ((1 : ReeMatrixGroup n) : ReeBorelCosets n)) :
    reeIntermediateDifferentIdealSheafLength n
      (gluedCoverMap n ((matrixCurveAction n g⁻¹).hom (markedPoint n))) =
        (intermediateWildDifferentExponent n : ℕ∞) := by
  let U : PrimeSpectrum (reeQuotientInverseNormalization n) := ⟨g⁻¹ • RingHom.ker φ, inferInstance⟩
  have hn : U.asIdeal ≠ ⊥ := by
    intro he
    change g⁻¹ • RingHom.ker φ = ⊥ at he
    have hc := congrArg (fun J : Ideal (reeQuotientInverseNormalization n) => g • J) he
    exact reeMarkedInverseFullPrime_ne_bot n φ ha (by
      simpa only [smul_inv_smul, Ideal.smul_bot] using hc)
  have hp : reeQuotientInverseNormalizationChart n U = (matrixCurveAction n g⁻¹).hom (markedPoint n) :=
    reeMarkedInverseConjugate_chart_point n φ ha g
  have ht := reeInverseNormalizationTower_actualGlobalDifferent_length n U hn
  change Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) (g⁻¹ • RingHom.ker φ) =
    Ladic.localizedDifferentLength (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) (g⁻¹ • RingHom.ker φ) +
      (Ladic.schemeStalkRamificationIndex (gluedCoverMap n) (reeQuotientInverseNormalizationChart n U) : ℕ∞) *
        reeIntermediateDifferentIdealSheafLength n (gluedCoverMap n (reeQuotientInverseNormalizationChart n U)) at ht
  have hf : Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) U.asIdeal =
      (markedDifferentExponent n : ℕ∞) := reeMarkedInverseConjugate_full_native_different_length n φ ha g
  have hu : Ladic.localizedDifferentLength (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) U.asIdeal =
      (q n - 2 : ℕ) := reeMarkedInverseConjugate_other_native_upper_length n φ ha g hg
  have hi : Ladic.schemeStalkRamificationIndex (gluedCoverMap n) (reeQuotientInverseNormalizationChart n U) = q n - 1 :=
    (congrArg (Ladic.schemeStalkRamificationIndex (gluedCoverMap n)) hp).trans
      ((reeMarkedInverseConjugate_upper_scheme_index n φ ha g).trans (if_neg hg))
  have hic : (Ladic.schemeStalkRamificationIndex (gluedCoverMap n) (reeQuotientInverseNormalizationChart n U) : ℕ∞) =
      (q n - 1 : ℕ) := congrArg (fun k : ℕ => (k : ℕ∞)) hi
  have hd := congrArg (fun x => reeIntermediateDifferentIdealSheafLength n (gluedCoverMap n x)) hp
  exact intermediateWildDifferentLength_of_tower n _
    (hf.symm.trans (ht.trans (congrArg₂ (fun a b : ℕ∞ => a + b) hu
      (congrArg₂ (fun a b : ℕ∞ => a * b) hic hd))))

theorem reeMarkedInverseConjugate_other_intermediate_scheme_different_length (g : ReeMatrixGroup n)
    (hg : (g : ReeBorelCosets n) ≠ ((1 : ReeMatrixGroup n) : ReeBorelCosets n)) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
      (gluedCoverMap n ((matrixCurveAction n g⁻¹).hom (markedPoint n))) =
        (intermediateWildDifferentExponent n : ℕ∞) :=
  ((reeIntermediateDifferentIdealSheafLength_eq_native n _).trans
    (reeIntermediateNativeDifferentLength_eq_stalk n _)).symm.trans
      (reeMarkedInverseConjugate_other_intermediate_different_length n φ ha g hg)
end Inverse

theorem reeMarkedConjugate_other_intermediate_scheme_different_length (n : ℕ) (g : ReeMatrixGroup n)
    (hg : (g : ReeBorelCosets n) ≠ ((1 : ReeMatrixGroup n) : ReeBorelCosets n)) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
      (gluedCoverMap n ((matrixCurveAction n g⁻¹).hom (markedPoint n))) =
        (intermediateWildDifferentExponent n : ℕ∞) := by
  rcases reeQuotientNormalization_fieldPoint_factors n (markedGeometricPoint n) with
    ⟨φ, ha⟩ | ⟨φ, ha⟩
  · exact reeMarkedOrdinaryConjugate_other_intermediate_scheme_different_length n φ ha g hg
  · exact reeMarkedInverseConjugate_other_intermediate_scheme_different_length n φ ha g hg

theorem reeMarkedWeyl_intermediate_scheme_different_length (n : ℕ) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
      (gluedCoverMap n ((matrixCurveAction n (matrixGroupWeyl n)⁻¹).hom (markedPoint n))) =
        (intermediateWildDifferentExponent n : ℕ∞) :=
  reeMarkedConjugate_other_intermediate_scheme_different_length n (matrixGroupWeyl n)
    (matrixMarkedCosets_weyl_ne_one n)

theorem reeOtherMarked_intermediate_scheme_different_length (n : ℕ) (x : gluedScheme n)
    (hx : x ∈ reeMarkedOrbit n) (hne : x ≠ markedPoint n) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n) (gluedCoverMap n x) =
        (intermediateWildDifferentExponent n : ℕ∞) := by
  obtain ⟨g, hg⟩ := hx
  have hc : ((g⁻¹ : ReeMatrixGroup n) : ReeBorelCosets n) ≠ ((1 : ReeMatrixGroup n) : ReeBorelCosets n) := by
    intro he
    have hm : g ∈ (matrixGroupBorel n).range := by
      simpa only [inv_inv, mul_one] using QuotientGroup.eq.mp he
    exact hne (hg.symm.trans ((matrixCurveAction_fixes_markedPoint_iff n g).mpr hm))
  simpa only [inv_inv, hg] using
    reeMarkedConjugate_other_intermediate_scheme_different_length n g⁻¹ hc

theorem reeOtherMarked_intermediate_different_ideal_sheaf_length (n : ℕ) (x : gluedScheme n)
    (hx : x ∈ reeMarkedOrbit n) (hne : x ≠ markedPoint n) :
    reeIntermediateDifferentIdealSheafLength n (gluedCoverMap n x) =
        (intermediateWildDifferentExponent n : ℕ∞) :=
  ((reeIntermediateDifferentIdealSheafLength_eq_native n _).trans
    (reeIntermediateNativeDifferentLength_eq_stalk n _)).trans
      (reeOtherMarked_intermediate_scheme_different_length n x hx hne)

end Ree.RationalEquationField
