/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAirySecondInfinityFunctionField
import Ladic.OriginalSuzukiAiryFirstInfinityFunctionField
import Ladic.OriginalSuzukiAiryGenericShiftedPresentation
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! The second infinity fraction field is the same original rational Witt
field. Both stages are identified by their coordinates; the shifted second
parameter is transported using the first chart equation. -/
noncomputable section
namespace Suzuki
open Polynomial
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

def originalAiryFirstLocalFunctionFieldEquiv (n : ℕ) :
    OriginalAiryFirstLocalField K n ≃+* OriginalAiryFirstASField K n :=
  (FractionRing.algEquiv (OriginalAiryFirstInfinityLocalRing K n)
    (FractionRing (OriginalAiryFirstInfinityAlgebra K n))).toRingEquiv.trans
    (originalAiryFirstInfinityFunctionFieldEquiv n)

theorem originalAiryFirstLocalFunctionFieldEquiv_chart (n : ℕ)
    (z : OriginalAiryFirstInfinityAlgebra K n) :
    originalAiryFirstLocalFunctionFieldEquiv n
      (algebraMap (OriginalAiryFirstInfinityLocalRing K n) _
        (algebraMap (OriginalAiryFirstInfinityAlgebra K n) _ z)) =
      originalAiryFirstInfinityGenericMap n z := by
  let A := OriginalAiryFirstInfinityAlgebra K n
  let R := OriginalAiryFirstInfinityLocalRing K n
  let E : FractionRing R ≃ₐ[R] FractionRing A := FractionRing.algEquiv R (FractionRing A)
  have he : E (algebraMap R (FractionRing R) (algebraMap A R z)) =
      algebraMap A (FractionRing A) z := by
    exact (E.commutes (algebraMap A R z)).trans
      (IsScalarTower.algebraMap_apply A R (FractionRing A) z).symm
  change originalAiryFirstInfinityFunctionFieldEquiv n
    (E (algebraMap R (FractionRing R) (algebraMap A R z))) = _
  exact (congrArg (originalAiryFirstInfinityFunctionFieldEquiv n) he).trans
    (originalAiryFirstInfinityFractionMap_algebraMap n z)

def originalAiryActualFirstStageEquiv (n : ℕ) (a : K) :
    OriginalAiryGenericFirstStage K n a ≃ₐ[RatFunc K] OriginalAiryFirstASField K n :=
  AdjoinRoot.algEquivOfEq (RatFunc K)
    (asPolynomial ((originalAiryGenericWittPhase n a).coeff 0))
    (asPolynomial (algebraMap K[X] (RatFunc K) (X ^ e n)))
    (congrArg asPolynomial (originalAiryFirstAS_actual_parameter n a))

theorem originalAiryActualFirstStageEquiv_root (n : ℕ) (a : K) :
    originalAiryActualFirstStageEquiv n a (asGenerator ((originalAiryGenericWittPhase n a).coeff 0)) =
      asGenerator (algebraMap K[X] (RatFunc K) (X ^ e n)) :=
by
  unfold originalAiryActualFirstStageEquiv
  exact AdjoinRoot.algEquivOfEq_root _ _ _

def originalAiryFixedShiftedParameter (n : ℕ) (a : K) : OriginalAiryFirstASField K n :=
  asGenerator (algebraMap K[X] (RatFunc K) (X ^ e n)) ^ (h n + 1) +
    asGenerator (algebraMap K[X] (RatFunc K) (X ^ e n)) ^ (2 * h n + 1) +
    algebraMap (RatFunc K) (OriginalAiryFirstASField K n)
      (algebraMap K[X] (RatFunc K) (C a * X))

theorem originalAiryFirstLocalFunctionFieldEquiv_parameter (n : ℕ) (a : K) :
    originalAiryFirstLocalFunctionFieldEquiv n (originalAirySecondInfinityFractionParameter n a) =
      originalAiryFixedShiftedParameter n a := by
  let R := OriginalAiryFirstInfinityLocalRing K n
  let F := OriginalAiryFirstLocalField K n
  let G := OriginalAiryFirstASField K n
  let E : F ≃+* G := originalAiryFirstLocalFunctionFieldEquiv n
  let m := algebraMap R F
  let d := m (originalAiryFirstInfinityLocalU n)
  let t := m (originalAiryFirstInfinityLocalT n)
  let q := m (originalAiryFirstInfinityLocalQ n)
  let k := originalAiryFirstInfinityWeight n
  let x : G := algebraMap (RatFunc K) G RatFunc.X
  let u : G := asGenerator (algebraMap K[X] (RatFunc K) (X ^ e n))
  have hd : d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
    (originalAiryFirstInfinityLocalU_ne_zero n)
  have hdt : d ^ 2 = t * q := by
    have hf : originalAiryFirstInfinityLocalU (K := K) n ^ 2 =
        originalAiryFirstInfinityLocalT n * originalAiryFirstInfinityLocalQ n := by
      simpa only [originalAiryFirstInfinityLocalQ] using originalAiryFirstInfinityLocal_factorization n
    simpa only [map_pow, map_mul] using congrArg m hf
  have ht : t ≠ 0 := by
    intro ht
    have hz : d ^ 2 = 0 := by simpa only [ht, zero_mul] using hdt
    exact pow_ne_zero 2 hd hz
  have hq : q = d ^ 2 / t := (eq_div_iff ht).mpr (by simpa only [mul_comm] using hdt.symm)
  have hk : 2 * k = e n + 1 := originalAiryFirstInfinityWeight_twice n
  have hu : q ^ k / d ^ e n = d / t ^ k := by
    calc
      _ = (d ^ (2 * k) / t ^ k) / d ^ e n := by rw [hq, div_pow, ← pow_mul]
      _ = (d ^ e n * d) / (t ^ k * d ^ e n) := by rw [hk, pow_succ, div_div]
      _ = d / t ^ k := by
        rw [mul_comm (t ^ k) (d ^ e n)]
        exact mul_div_mul_left d (t ^ k) (pow_ne_zero (e n) hd)
  have hx : q / d ^ 2 = t⁻¹ :=
    (congrArg (fun z : F => z / d ^ 2) hq).trans
      (div_div_cancel_left' (pow_ne_zero 2 hd))
  have hEt : E t = x⁻¹ := by
    have hh := (originalAiryFirstLocalFunctionFieldEquiv_chart (K := K) n
      (originalAiryFirstInfinityT (K := K) n)).trans
      (originalAiryFirstInfinityGenericMap_T (K := K) n)
    have htLocal : originalAiryFirstInfinityLocalT (K := K) n =
        algebraMap (OriginalAiryFirstInfinityAlgebra K n) R
          (originalAiryFirstInfinityT (K := K) n) := rfl
    have he : E t = originalAiryFirstASInverseX n :=
      (congrArg (fun z : R => E (m z)) htLocal).trans hh
    exact he.trans (map_inv₀ (algebraMap (RatFunc K) G) RatFunc.X)
  have hEd : E d = x⁻¹ ^ k * u := by
    have hh := (originalAiryFirstLocalFunctionFieldEquiv_chart (K := K) n
      (originalAiryFirstInfinityU (K := K) n)).trans
      (originalAiryFirstInfinityGenericMap_U (K := K) n)
    have hdLocal : originalAiryFirstInfinityLocalU (K := K) n =
        algebraMap (OriginalAiryFirstInfinityAlgebra K n) R
          (originalAiryFirstInfinityU (K := K) n) := rfl
    have he : E d = originalAiryFirstASInfinityU n :=
      (congrArg (fun z : R => E (m z)) hdLocal).trans hh
    have hi : originalAiryFirstASInverseX (K := K) n = x⁻¹ :=
      map_inv₀ (algebraMap (RatFunc K) G) RatFunc.X
    have hu : originalAiryFirstASInfinityU (K := K) n = x⁻¹ ^ k * u :=
      congrArg (fun z : G => z ^ k * u) hi
    exact he.trans hu
  have hx₀ : x ≠ 0 := (map_ne_zero_iff (algebraMap (RatFunc K) G)
    (RingHom.injective (algebraMap (RatFunc K) G))).mpr RatFunc.X_ne_zero
  have hEu : E (q ^ k / d ^ e n) = u := by
    have hp : E (t ^ k) = (x⁻¹) ^ k :=
      (map_pow E.toRingHom t k).trans (congrArg (fun z : G => z ^ k) hEt)
    have he : E (d / t ^ k) = ((x⁻¹) ^ k * u) / (x⁻¹) ^ k :=
      (map_div₀ E.toRingHom d (t ^ k)).trans (congrArg₂ (fun z w : G => z / w) hEd hp)
    exact (congrArg E hu).trans (he.trans
      (mul_div_cancel_left₀ u (pow_ne_zero k (inv_ne_zero hx₀))))
  have hEx : E (q / d ^ 2) = x :=
    (congrArg E hx).trans ((map_inv₀ E.toRingHom t).trans
      ((congrArg (fun z : G => z⁻¹) hEt).trans (inv_inv x)))
  have hEa : E (m (algebraMap K R a)) = algebraMap K G a := by
    have hh := originalAiryFirstLocalFunctionFieldEquiv_chart n
      (algebraMap K (OriginalAiryFirstInfinityAlgebra K n) a)
    have hc : E (algebraMap K F a) = algebraMap K G a := by
      simpa only [← IsScalarTower.algebraMap_apply, AlgHom.commutes] using hh
    exact (congrArg E (IsScalarTower.algebraMap_apply K R F a).symm).trans hc
  have hh := congrArg E (originalAirySecondInfinityFractionParameter_original n a)
  change E (originalAirySecondInfinityFractionParameter n a) =
    E ((q ^ k / d ^ e n) ^ (h n + 1) + (q ^ k / d ^ e n) ^ (2 * h n + 1) +
      m (algebraMap K R a) * (q / d ^ 2)) at hh
  have hp₁ : E ((q ^ k / d ^ e n) ^ (h n + 1)) = u ^ (h n + 1) :=
    (map_pow E.toRingHom _ _).trans (congrArg (fun z : G => z ^ (h n + 1)) hEu)
  have hp₂ : E ((q ^ k / d ^ e n) ^ (2 * h n + 1)) = u ^ (2 * h n + 1) :=
    (map_pow E.toRingHom _ _).trans (congrArg (fun z : G => z ^ (2 * h n + 1)) hEu)
  have hprod : E (m (algebraMap K R a) * (q / d ^ 2)) = algebraMap K G a * x :=
    (map_mul E.toRingHom _ _).trans (congrArg₂ (fun z w : G => z * w) hEa hEx)
  have hsum : E ((q ^ k / d ^ e n) ^ (h n + 1) + (q ^ k / d ^ e n) ^ (2 * h n + 1)) =
      u ^ (h n + 1) + u ^ (2 * h n + 1) :=
    (map_add E.toRingHom _ _).trans (congrArg₂ (fun z w : G => z + w) hp₁ hp₂)
  have hall := (map_add E.toRingHom
    ((q ^ k / d ^ e n) ^ (h n + 1) + (q ^ k / d ^ e n) ^ (2 * h n + 1))
    (m (algebraMap K R a) * (q / d ^ 2))).trans
      (congrArg₂ (fun z w : G => z + w) hsum hprod)
  have hh' := hh.trans hall
  change E (originalAirySecondInfinityFractionParameter n a) =
    u ^ (h n + 1) + u ^ (2 * h n + 1) +
      algebraMap (RatFunc K) G (algebraMap K[X] (RatFunc K) (C a * X))
  have hc : algebraMap (RatFunc K) G (algebraMap K[X] (RatFunc K) (C a * X)) =
      algebraMap K G a * x := by
    have hconst : algebraMap (RatFunc K) G (RatFunc.C a) = algebraMap K G a := by
      change algebraMap (RatFunc K) G (algebraMap K (RatFunc K) a) = _
      exact (IsScalarTower.algebraMap_apply K (RatFunc K) G a).symm
    calc
      _ = algebraMap (RatFunc K) G (RatFunc.C a * RatFunc.X) := by
        rw [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      _ = algebraMap (RatFunc K) G (RatFunc.C a) *
          algebraMap (RatFunc K) G RatFunc.X := map_mul _ _ _
      _ = algebraMap K G a * x := congrArg (fun z : G => z * x) hconst
  exact hh'.trans (congrArg (fun z : G => u ^ (h n + 1) + u ^ (2 * h n + 1) + z) hc.symm)

def originalAirySecondInfinityToFixedPresentation (n : ℕ) (a : K) :
    OriginalAirySecondShiftedField K n a ≃+* ASAlgebra (originalAiryFixedShiftedParameter n a) :=
  AdjoinRoot.mapRingEquiv (originalAiryFirstLocalFunctionFieldEquiv n)
    (asPolynomial (originalAirySecondInfinityFractionParameter n a))
    (asPolynomial (originalAiryFixedShiftedParameter n a)) (by
      have hp : (asPolynomial (originalAirySecondInfinityFractionParameter n a)).map
          (originalAiryFirstLocalFunctionFieldEquiv n).toRingHom =
          asPolynomial (originalAiryFixedShiftedParameter n a) := by
        simp only [asPolynomial, Polynomial.map_sub, Polynomial.map_add,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
        have hparam : (originalAiryFirstLocalFunctionFieldEquiv n).toRingHom
            (originalAirySecondInfinityFractionParameter n a) = originalAiryFixedShiftedParameter n a :=
          originalAiryFirstLocalFunctionFieldEquiv_parameter n a
        exact congrArg (fun z : OriginalAiryFirstASField K n => X ^ 2 + X - C z) hparam
      exact Associated.of_eq hp)

def originalAiryOriginalShiftedToFixedPresentation (n : ℕ) (a : K) :
    ASAlgebra (originalAiryGenericShiftedParameter n a) ≃+*
      ASAlgebra (originalAiryFixedShiftedParameter n a) :=
  AdjoinRoot.mapRingEquiv (originalAiryActualFirstStageEquiv n a).toRingEquiv
    (asPolynomial (originalAiryGenericShiftedParameter n a))
    (asPolynomial (originalAiryFixedShiftedParameter n a)) (by
      have hparam : originalAiryActualFirstStageEquiv n a (originalAiryGenericShiftedParameter n a) =
          originalAiryFixedShiftedParameter n a := by
        simp only [originalAiryGenericShiftedParameter, originalAiryFixedShiftedParameter,
          map_add, map_pow, originalAiryActualFirstStageEquiv_root, AlgEquiv.commutes]
      have hp : (asPolynomial (originalAiryGenericShiftedParameter n a)).map
          (originalAiryActualFirstStageEquiv n a).toRingEquiv.toRingHom =
          asPolynomial (originalAiryFixedShiftedParameter n a) := by
        simp only [asPolynomial, Polynomial.map_sub, Polynomial.map_add,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
        have hparam' : (originalAiryActualFirstStageEquiv n a).toRingEquiv.toRingHom
            (originalAiryGenericShiftedParameter n a) = originalAiryFixedShiftedParameter n a := hparam
        exact congrArg (fun z : OriginalAiryFirstASField K n => X ^ 2 + X - C z) hparam'
      exact Associated.of_eq hp)

def originalAiryFullInfinityFunctionFieldEquiv (n : ℕ) (a : K) :
    FractionRing (OriginalAirySecondInfinityAlgebra K n a) ≃+*
      WittAlgebra (originalAiryGenericWittPhase n a) :=
  ((originalAirySecondInfinityFunctionFieldEquiv n a).trans
    (originalAirySecondInfinityToFixedPresentation n a)).trans
      (((originalAiryGenericShiftedPresentation n a).toRingEquiv.trans
        (originalAiryOriginalShiftedToFixedPresentation n a)).symm)

def originalAiryFullInfinityLocalFieldEquiv (n : ℕ) (a : K) :
    FractionRing (OriginalAirySecondInfinityLocalRing K n a) ≃+*
      WittAlgebra (originalAiryGenericWittPhase n a) :=
  (FractionRing.algEquiv (OriginalAirySecondInfinityLocalRing K n a)
    (FractionRing (OriginalAirySecondInfinityAlgebra K n a))).toRingEquiv.trans
    (originalAiryFullInfinityFunctionFieldEquiv n a)

end Suzuki
