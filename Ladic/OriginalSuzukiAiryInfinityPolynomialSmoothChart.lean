/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAirySecondInfinityDVR
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Localization.Away.Basic

/-! A finite three-coordinate, two-equation chart for the original second
infinity order. Its origin is contained in a standard-smooth principal open of
relative dimension one. The origin localization must subsequently be
identified with the original nested DVR before transporting smoothness. -/
noncomputable section
namespace Suzuki
open MvPolynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 2]

abbrev OriginalAiryInfinityPolynomialRing (K : Type) [Field K] := MvPolynomial (Fin 3) K

def originalAiryInfinityPolynomialQ (n : ℕ) : OriginalAiryInfinityPolynomialRing K :=
  1 - X 0 ^ (originalAiryFirstInfinityWeight n - 1) * X 1

def originalAiryInfinityPolynomialUnit (n : ℕ) (a : K) : OriginalAiryInfinityPolynomialRing K :=
  originalAiryInfinityPolynomialQ n ^ (originalAiryFirstInfinityWeight n * (2 * h n + 1)) +
    X 1 ^ (h n * e n) *
      originalAiryInfinityPolynomialQ n ^ (originalAiryFirstInfinityWeight n * (h n + 1)) +
    C a * X 1 ^ (originalAirySecondInfinityPole n - 2) * originalAiryInfinityPolynomialQ n

def originalAiryInfinityPolynomialRelation (n : ℕ) (a : K) :
    Fin 2 → OriginalAiryInfinityPolynomialRing K :=
  ![X 1 ^ 2 + X 0 ^ originalAiryFirstInfinityWeight n * X 1 - X 0,
    X 2 ^ 2 + X 1 ^ originalAirySecondInfinityWeight n * X 2 -
      X 1 * originalAiryInfinityPolynomialUnit n a]

abbrev OriginalAiryInfinityPolynomialChart (n : ℕ) (a : K) :=
  OriginalAiryInfinityPolynomialRing K ⧸ Ideal.span (Set.range (originalAiryInfinityPolynomialRelation n a))

def originalAiryInfinityPolynomialOrigin : OriginalAiryInfinityPolynomialRing K →+* K :=
  eval₂Hom (RingHom.id K) (fun _ => 0)

private theorem infinityPolynomial_positive (n : ℕ) :
    0 < originalAiryFirstInfinityWeight n ∧ 0 < h n * e n ∧
      0 < originalAirySecondInfinityPole n - 2 := by
  have hh := h_pos n
  have he := e_pos n
  have hp : 3 ≤ (2 * h n + 1) * e n := by
    calc
      3 = (2 * 1 + 1) * 1 := by decide
      _ ≤ (2 * h n + 1) * e n := Nat.mul_le_mul (by omega) (by omega)
  dsimp only [originalAiryFirstInfinityWeight, originalAirySecondInfinityPole]
  exact ⟨by omega, Nat.mul_pos hh he, by omega⟩

theorem originalAiryInfinityPolynomialUnit_origin (n : ℕ) (a : K) :
    originalAiryInfinityPolynomialOrigin (originalAiryInfinityPolynomialUnit n a) = 1 := by
  obtain ⟨hk, he, hm⟩ := infinityPolynomial_positive n
  simp [originalAiryInfinityPolynomialOrigin, originalAiryInfinityPolynomialUnit,
    originalAiryInfinityPolynomialQ, zero_pow he.ne', zero_pow hm.ne']

def originalAiryInfinityPolynomialChartOrigin (n : ℕ) (a : K) :
    OriginalAiryInfinityPolynomialChart n a →+* K :=
  Ideal.Quotient.lift _ originalAiryInfinityPolynomialOrigin (by
    change Ideal.span (Set.range (originalAiryInfinityPolynomialRelation n a)) ≤
      RingHom.ker originalAiryInfinityPolynomialOrigin
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;>
      simp [RingHom.mem_ker, originalAiryInfinityPolynomialRelation,
        originalAiryInfinityPolynomialOrigin])

def originalAiryInfinityPolynomialNativeCoordinates (n : ℕ) (a : K) :
    Fin 3 → OriginalAirySecondInfinityLocalRing K n a :=
  ![algebraMap (OriginalAiryFirstInfinityLocalRing K n)
      (OriginalAirySecondInfinityLocalRing K n a) (originalAiryFirstInfinityLocalT n),
    originalAirySecondInfinityLocalU n a, originalAirySecondInfinityLocalV n a]

def originalAiryInfinityPolynomialToNative (n : ℕ) (a : K) :
    OriginalAiryInfinityPolynomialRing K →+* OriginalAirySecondInfinityLocalRing K n a :=
  eval₂Hom (algebraMap K _) (originalAiryInfinityPolynomialNativeCoordinates n a)

theorem originalAiryInfinityPolynomialToNative_X (n : ℕ) (a : K) (i : Fin 3) :
    originalAiryInfinityPolynomialToNative n a (X i) =
      originalAiryInfinityPolynomialNativeCoordinates n a i :=
  eval₂Hom_X' _ _ _

theorem originalAiryInfinityPolynomialToNative_C (n : ℕ) (a c : K) :
    originalAiryInfinityPolynomialToNative n a (C c) =
      algebraMap K (OriginalAirySecondInfinityLocalRing K n a) c :=
  eval₂Hom_C _ _ _

theorem originalAiryInfinityPolynomialQ_native (n : ℕ) (a : K) :
    originalAiryInfinityPolynomialToNative n a (originalAiryInfinityPolynomialQ n) =
      algebraMap (OriginalAiryFirstInfinityLocalRing K n)
        (OriginalAirySecondInfinityLocalRing K n a) (originalAiryFirstInfinityLocalQ n) := by
  let R₁ := OriginalAiryFirstInfinityLocalRing K n
  let R₂ := OriginalAirySecondInfinityLocalRing K n a
  let A := OriginalAirySecondInfinityAlgebra K n a
  have hU : originalAirySecondInfinityLocalU n a =
      algebraMap R₁ R₂ (originalAiryFirstInfinityLocalU n) :=
    (IsScalarTower.algebraMap_apply R₁ A R₂ (originalAiryFirstInfinityLocalU n)).symm
  simp only [originalAiryInfinityPolynomialQ, map_sub, map_one, map_mul, map_pow,
    originalAiryInfinityPolynomialToNative_X, originalAiryInfinityPolynomialNativeCoordinates,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change 1 - algebraMap R₁ R₂ (originalAiryFirstInfinityLocalT n) ^
      (originalAiryFirstInfinityWeight n - 1) * originalAirySecondInfinityLocalU n a = _
  rw [hU]
  change _ = algebraMap R₁ R₂ (algebraMap (OriginalAiryFirstInfinityAlgebra K n) R₁
    (1 - originalAiryFirstInfinityT n ^ (originalAiryFirstInfinityWeight n - 1) *
      originalAiryFirstInfinityU n))
  simp only [map_sub, map_one, map_mul, map_pow]
  rfl

theorem originalAiryInfinityPolynomialUnit_native (n : ℕ) (a : K) :
    originalAiryInfinityPolynomialToNative n a (originalAiryInfinityPolynomialUnit n a) =
      algebraMap (OriginalAiryFirstInfinityLocalRing K n)
        (OriginalAirySecondInfinityLocalRing K n a) (originalAirySecondInfinityUnit n a) := by
  let R₁ := OriginalAiryFirstInfinityLocalRing K n
  let R₂ := OriginalAirySecondInfinityLocalRing K n a
  let A := OriginalAirySecondInfinityAlgebra K n a
  have hU : originalAirySecondInfinityLocalU n a =
      algebraMap R₁ R₂ (originalAiryFirstInfinityLocalU n) :=
    (IsScalarTower.algebraMap_apply R₁ A R₂ (originalAiryFirstInfinityLocalU n)).symm
  have hK : algebraMap K R₂ a = algebraMap R₁ R₂ (algebraMap K R₁ a) :=
    IsScalarTower.algebraMap_apply K R₁ R₂ a
  simp only [originalAiryInfinityPolynomialUnit, map_add, map_mul, map_pow,
    originalAiryInfinityPolynomialToNative_C, originalAiryInfinityPolynomialToNative_X,
    originalAiryInfinityPolynomialNativeCoordinates, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  rw [originalAiryInfinityPolynomialQ_native]
  change _ = algebraMap R₁ R₂ (originalAirySecondInfinityUnit n a)
  rw [originalAirySecondInfinityUnit]
  simp only [map_add, map_mul, map_pow, hU]
  let u : R₂ := algebraMap R₁ R₂ (originalAiryFirstInfinityLocalU n)
  let q : R₂ := algebraMap R₁ R₂ (originalAiryFirstInfinityLocalQ n)
  have hK' : algebraMap K (OriginalAirySecondInfinityLocalRing K n a) a =
      algebraMap R₁ R₂ (algebraMap K (OriginalAiryFirstInfinityLocalRing K n) a) :=
    IsScalarTower.algebraMap_apply K (OriginalAiryFirstInfinityLocalRing K n)
      (OriginalAirySecondInfinityLocalRing K n a) a
  change q ^ (originalAiryFirstInfinityWeight n * (2 * h n + 1)) +
      u ^ (h n * e n) * q ^ (originalAiryFirstInfinityWeight n * (h n + 1)) +
      algebraMap K (OriginalAirySecondInfinityLocalRing K n a) a *
        u ^ (originalAirySecondInfinityPole n - 2) * q =
    q ^ (originalAiryFirstInfinityWeight n * (2 * h n + 1)) +
      u ^ (h n * e n) * q ^ (originalAiryFirstInfinityWeight n * (h n + 1)) +
      algebraMap R₁ R₂ (algebraMap K (OriginalAiryFirstInfinityLocalRing K n) a) *
        u ^ (originalAirySecondInfinityPole n - 2) * q
  exact congrArg (fun c : R₂ => q ^ (originalAiryFirstInfinityWeight n * (2 * h n + 1)) +
    u ^ (h n * e n) * q ^ (originalAiryFirstInfinityWeight n * (h n + 1)) +
    c * u ^ (originalAirySecondInfinityPole n - 2) * q) hK'

theorem originalAiryInfinityPolynomialRelation_native (n : ℕ) (a : K) (i : Fin 2) :
    originalAiryInfinityPolynomialToNative n a (originalAiryInfinityPolynomialRelation n a i) = 0 := by
  let R₁ := OriginalAiryFirstInfinityLocalRing K n
  let R₂ := OriginalAirySecondInfinityLocalRing K n a
  let A₁ := OriginalAiryFirstInfinityAlgebra K n
  let A₂ := OriginalAirySecondInfinityAlgebra K n a
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · have hh := congrArg (algebraMap A₁ R₂) (originalAiryFirstInfinity_equation (K := K) n)
    simp only [map_add, map_mul, map_pow] at hh
    have ht : algebraMap A₁ R₂ (originalAiryFirstInfinityT n) =
        algebraMap R₁ R₂ (originalAiryFirstInfinityLocalT n) :=
      IsScalarTower.algebraMap_apply A₁ R₁ R₂ (originalAiryFirstInfinityT n)
    have hu : algebraMap A₁ R₂ (originalAiryFirstInfinityU n) =
        originalAirySecondInfinityLocalU n a :=
      (IsScalarTower.algebraMap_apply A₁ R₁ R₂ (originalAiryFirstInfinityU n)).trans
        (IsScalarTower.algebraMap_apply R₁ A₂ R₂ (originalAiryFirstInfinityLocalU n))
    change originalAiryInfinityPolynomialToNative n a
      (X 1 ^ 2 + X 0 ^ originalAiryFirstInfinityWeight n * X 1 - X 0) = 0
    simp only [map_sub, map_add, map_mul, map_pow, originalAiryInfinityPolynomialToNative_X,
      originalAiryInfinityPolynomialNativeCoordinates, Matrix.cons_val_one]
    change originalAirySecondInfinityLocalU n a ^ 2 +
      algebraMap R₁ R₂ (originalAiryFirstInfinityLocalT n) ^ originalAiryFirstInfinityWeight n *
        originalAirySecondInfinityLocalU n a - algebraMap R₁ R₂ (originalAiryFirstInfinityLocalT n) = 0
    exact sub_eq_zero.mpr (by simpa only [ht, hu] using hh)
  · have hh := AdjoinRoot.eval₂_root (originalAirySecondInfinityPolynomial (K := K) n a)
    change Polynomial.eval₂
      (algebraMap (OriginalAiryFirstInfinityLocalRing K n)
        (OriginalAirySecondInfinityAlgebra K n a)) (originalAirySecondInfinityV n a)
      (Polynomial.X ^ 2 + Polynomial.C (originalAiryFirstInfinityLocalU n ^
        originalAirySecondInfinityWeight n) * Polynomial.X -
          Polynomial.C (originalAiryFirstInfinityLocalU n * originalAirySecondInfinityUnit n a)) = 0 at hh
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, map_mul, map_pow] at hh
    have hh₂ := congrArg
      (algebraMap (OriginalAirySecondInfinityAlgebra K n a)
        (OriginalAirySecondInfinityLocalRing K n a)) hh
    have hu : algebraMap (OriginalAirySecondInfinityAlgebra K n a)
        (OriginalAirySecondInfinityLocalRing K n a)
        (algebraMap (OriginalAiryFirstInfinityLocalRing K n)
          (OriginalAirySecondInfinityAlgebra K n a) (originalAiryFirstInfinityLocalU n)) =
        originalAirySecondInfinityLocalU n a := rfl
    have hc : algebraMap (OriginalAirySecondInfinityAlgebra K n a)
        (OriginalAirySecondInfinityLocalRing K n a)
        (algebraMap (OriginalAiryFirstInfinityLocalRing K n)
          (OriginalAirySecondInfinityAlgebra K n a) (originalAirySecondInfinityUnit n a)) =
        algebraMap (OriginalAiryFirstInfinityLocalRing K n)
          (OriginalAirySecondInfinityLocalRing K n a) (originalAirySecondInfinityUnit n a) :=
      (IsScalarTower.algebraMap_apply (OriginalAiryFirstInfinityLocalRing K n)
        (OriginalAirySecondInfinityAlgebra K n a) (OriginalAirySecondInfinityLocalRing K n a)
        (originalAirySecondInfinityUnit n a)).symm
    change originalAiryInfinityPolynomialToNative n a
      (X 2 ^ 2 + X 1 ^ originalAirySecondInfinityWeight n * X 2 -
        X 1 * originalAiryInfinityPolynomialUnit n a) = 0
    simp only [map_sub, map_add, map_mul, map_pow, originalAiryInfinityPolynomialToNative_X,
      originalAiryInfinityPolynomialNativeCoordinates, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    rw [originalAiryInfinityPolynomialUnit_native]
    change originalAirySecondInfinityLocalV n a ^ 2 +
      originalAirySecondInfinityLocalU n a ^ originalAirySecondInfinityWeight n *
        originalAirySecondInfinityLocalV n a - originalAirySecondInfinityLocalU n a *
          algebraMap (OriginalAiryFirstInfinityLocalRing K n)
            (OriginalAirySecondInfinityLocalRing K n a) (originalAirySecondInfinityUnit n a) = 0
    simpa only [map_sub, map_add, map_mul, map_pow, map_zero, hu, hc,
      originalAirySecondInfinityLocalV] using hh₂

def originalAiryInfinityPolynomialChartToNative (n : ℕ) (a : K) :
    OriginalAiryInfinityPolynomialChart n a →+* OriginalAirySecondInfinityLocalRing K n a :=
  Ideal.Quotient.lift _ (originalAiryInfinityPolynomialToNative n a) (by
    change Ideal.span (Set.range (originalAiryInfinityPolynomialRelation n a)) ≤
      RingHom.ker (originalAiryInfinityPolynomialToNative n a)
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (originalAiryInfinityPolynomialRelation_native n a i))

def originalAiryInfinityPolynomialPresentation (n : ℕ) (a : K) :
    Algebra.PreSubmersivePresentation K (OriginalAiryInfinityPolynomialChart n a) (Fin 3) (Fin 2) where
  toPresentation := Algebra.Presentation.naive (v := originalAiryInfinityPolynomialRelation n a)
  map i := ⟨i.val, by omega⟩
  map_inj i j hij := Fin.ext (congrArg (fun x : Fin 3 => x.val) hij)

def originalAiryInfinityPolynomialJacobian (n : ℕ) (a : K) : OriginalAiryInfinityPolynomialChart n a :=
  (originalAiryInfinityPolynomialPresentation n a).jacobian

theorem originalAiryInfinityPolynomialJacobian_origin (n : ℕ) (a : K) :
    originalAiryInfinityPolynomialChartOrigin n a (originalAiryInfinityPolynomialJacobian n a) = 1 := by
  let P := originalAiryInfinityPolynomialPresentation (K := K) n a
  let ε := originalAiryInfinityPolynomialOrigin (K := K)
  obtain ⟨hk, he, hm⟩ := infinityPolynomial_positive n
  have hc : ε (originalAiryInfinityPolynomialUnit n a) = 1 :=
    originalAiryInfinityPolynomialUnit_origin n a
  have h00 : ε (pderiv (0 : Fin 3) (originalAiryInfinityPolynomialRelation n a 0)) = -1 := by
    simp [originalAiryInfinityPolynomialRelation, ε, originalAiryInfinityPolynomialOrigin,
      pderiv_pow, pderiv_mul]
  have h01 : ε (pderiv (1 : Fin 3) (originalAiryInfinityPolynomialRelation n a 0)) = 0 := by
    simp [originalAiryInfinityPolynomialRelation, ε, originalAiryInfinityPolynomialOrigin,
      pderiv_pow, pderiv_mul, zero_pow hk.ne']
  have h10 : ε (pderiv (0 : Fin 3) (originalAiryInfinityPolynomialRelation n a 1)) = 0 := by
    simp [originalAiryInfinityPolynomialRelation, ε, originalAiryInfinityPolynomialOrigin,
      pderiv_pow, pderiv_mul]
  have h11 : ε (pderiv (1 : Fin 3) (originalAiryInfinityPolynomialRelation n a 1)) = -1 := by
    simp only [originalAiryInfinityPolynomialRelation, Matrix.cons_val_one,
      Matrix.cons_val_zero, map_sub, map_add, pderiv_pow, pderiv_mul, map_mul,
      map_pow, ε, pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1), pderiv_X_self,
      originalAiryInfinityPolynomialOrigin, eval₂Hom_X', map_zero, map_one,
      mul_zero, zero_mul, zero_add, add_zero]
    change (0 : K) - 1 * ε (originalAiryInfinityPolynomialUnit n a) = -1
    simpa only [hc, one_mul, zero_sub]
  change originalAiryInfinityPolynomialChartOrigin n a P.jacobian = 1
  rw [P.jacobian_eq_jacobiMatrix_det, Matrix.det_fin_two]
  change ε (P.jacobiMatrix 0 0 * P.jacobiMatrix 1 1 -
    P.jacobiMatrix 0 1 * P.jacobiMatrix 1 0) = 1
  simp only [map_sub, map_mul, Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change ε (pderiv 0 (originalAiryInfinityPolynomialRelation n a 0)) *
    ε (pderiv 1 (originalAiryInfinityPolynomialRelation n a 1)) -
    ε (pderiv 0 (originalAiryInfinityPolynomialRelation n a 1)) *
    ε (pderiv 1 (originalAiryInfinityPolynomialRelation n a 0)) = 1
  rw [h00, h11, h01, h10]
  ring

abbrev OriginalAiryInfinitySmoothChart (n : ℕ) (a : K) :=
  Localization.Away (originalAiryInfinityPolynomialJacobian n a)

instance originalAiryInfinitySmoothChart_standardSmooth (n : ℕ) (a : K) :
    Algebra.IsStandardSmooth K (OriginalAiryInfinitySmoothChart n a) := by
  let A := OriginalAiryInfinityPolynomialChart n a
  let S := OriginalAiryInfinitySmoothChart n a
  let P := originalAiryInfinityPolynomialPresentation n a
  letI : IsLocalization.Away P.jacobian S := by
    change IsLocalization.Away (originalAiryInfinityPolynomialJacobian n a)
      (Localization.Away (originalAiryInfinityPolynomialJacobian n a))
    infer_instance
  let Q := Algebra.PreSubmersivePresentation.localizationAway S P.jacobian
  let T : Algebra.SubmersivePresentation K S (Unit ⊕ Fin 3) (Unit ⊕ Fin 2) := {
    toPreSubmersivePresentation := Q.comp P
    jacobian_isUnit := by
      rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
        Algebra.smul_def]
      change IsUnit (algebraMap A S P.jacobian *
        (Algebra.PreSubmersivePresentation.localizationAway S P.jacobian).jacobian)
      rw [Algebra.PreSubmersivePresentation.localizationAway_jacobian]
      exact (IsLocalization.Away.algebraMap_isUnit (S := S) P.jacobian).mul
        (IsLocalization.Away.algebraMap_isUnit (S := S) P.jacobian)
  }
  exact T.isStandardSmooth

end Suzuki
