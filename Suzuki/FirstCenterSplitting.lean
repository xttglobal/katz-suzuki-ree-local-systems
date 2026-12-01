/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstCenterClusters
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-! The constructed centers exhaust the degree of the original center
polynomial, proving that it splits in the first extension.
-/

namespace Suzuki

open Polynomial

abbrev CenterRootIndex (n : ℕ) := (SuzukiField n)ˣ × {t : SuzukiField n // V n t = 0}

theorem centerRootIndex_card (n : ℕ) : Nat.card (CenterRootIndex n) = h n * D n := by
  rw [Nat.card_prod, Nat.card_units, field_card, V_roots_card]
  simp only [D]
  ring

variable (k : Type*) [Field k] [CharP k 2] [IsAlgClosed k] (n : ℕ)

omit [CharP k 2] [IsAlgClosed k] in
theorem first_s_ne_zero :
    algebraMap (LaurentSeries k) (FirstExtension k n) (localS k) ≠ 0 :=
  (firstValuation k n).ne_zero_iff.mp
    (ne_of_gt (lt_trans zero_lt_one (firstValuation_s_gt_one k n)))

omit [IsAlgClosed k] in
theorem first_center_polynomial_ne_zero :
    centerPolynomial n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)) ≠ 0 :=
  (centerPolynomial_separable n _ (first_s_ne_zero k n)).ne_zero

noncomputable def firstCenterRootMap (hn : 1 ≤ n) (c : SuzukiField n →+* k) :
    CenterRootIndex n →
      (centerPolynomial n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))).rootSet
        (FirstExtension k n) := fun p =>
  ⟨firstClusterCenter k n hn c p.1 p.2,
    (mem_rootSet_of_ne (first_center_polynomial_ne_zero k n)).mpr
      (by simpa only [IsRoot, aeval_def, Algebra.algebraMap_self, eval₂_id] using firstClusterCenter_isRoot k n hn c p.1 p.2)⟩

theorem firstCenterRootMap_injective (hn : 1 ≤ n) (c : SuzukiField n →+* k) :
    Function.Injective (firstCenterRootMap k n hn c) := by
  intro p r heq
  exact firstClusterCenter_injective k n hn c (congrArg Subtype.val heq)

theorem firstCenterRootMap_bijective (hn : 1 ≤ n) (c : SuzukiField n →+* k) :
    Function.Bijective (firstCenterRootMap k n hn c) := by
  apply (firstCenterRootMap_injective k n hn c).bijective_of_nat_card_le
  rw [centerRootIndex_card, ← centerPolynomial_natDegree n _ (first_s_ne_zero k n)]
  exact ncard_rootSet_le _ _

theorem first_center_root_count (hn : 1 ≤ n) (c : SuzukiField n →+* k) :
    Nat.card ((centerPolynomial n
      (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))).rootSet (FirstExtension k n)) =
      h n * D n := by
  rw [← Nat.card_eq_of_bijective _ (firstCenterRootMap_bijective k n hn c), centerRootIndex_card]

theorem first_center_polynomial_splits (hn : 1 ≤ n) (c : SuzukiField n →+* k) :
    (centerPolynomial n
      (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))).Splits := by
  classical
  apply splits_iff_card_roots.mpr
  apply le_antisymm (card_roots' _)
  rw [centerPolynomial_natDegree n _ (first_s_ne_zero k n), ← first_center_root_count k n hn c]
  simp only [Nat.card_eq_fintype_card, rootSet_def, aroots_def, Algebra.algebraMap_self,
    Polynomial.map_id, Finset.coe_sort_coe, Fintype.card_coe]
  exact Multiset.toFinset_card_le _

theorem first_center_roots_exhausted (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (a : FirstExtension k n)
    (ha : (centerPolynomial n
      (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))).IsRoot a) :
    ∃ p : CenterRootIndex n, firstClusterCenter k n hn c p.1 p.2 = a := by
  have hm : a ∈ (centerPolynomial n
      (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))).rootSet (FirstExtension k n) :=
    (mem_rootSet_of_ne (first_center_polynomial_ne_zero k n)).mpr
      (by simpa only [IsRoot, aeval_def, Algebra.algebraMap_self, eval₂_id] using ha)
  obtain ⟨p, hp⟩ := (firstCenterRootMap_bijective k n hn c).2 ⟨a, hm⟩
  exact ⟨p, congrArg Subtype.val hp⟩

theorem firstClusterCenter_correction (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : (SuzukiField n)ˣ) (t : {t : SuzukiField n // V n t = 0}) :
    firstValuation k n
      (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k) *
        (firstClusterCenter k n hn c z t - firstApproximateCenter k n c z)) ≤ 1 := by
  let s := algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)
  have heq : s * (firstClusterCenter k n hn c z t - firstApproximateCenter k n c z) =
      s * (firstExactCenter k n hn c z z.ne_zero - firstApproximateCenter k n c z) +
        (firstClusterCorrection k n hn c z t : FirstExtension k n) := by
    dsimp only [firstClusterCenter]
    change s * (_ + s⁻¹ * _ - _) = _
    rw [mul_sub, mul_add, ← mul_assoc, mul_inv_cancel₀ (show s ≠ 0 from first_s_ne_zero k n), one_mul]
    ring
  rw [heq]
  exact (firstValuation k n).map_add_le (firstExactCenter_correction k n hn c z z.ne_zero)
    ((firstValuationRing k n).valuation_le_one _)

theorem firstClusterCenter_distance_sq (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : (SuzukiField n)ˣ) (t : {t : SuzukiField n // V n t = 0}) :
    firstValuation k n (firstClusterCenter k n hn c z t - firstConstants k n c z) ^ 2 =
      (firstValuation k n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)))⁻¹ := by
  rw [first_bounded_correction_distance k n hn c z z.ne_zero _ (firstClusterCenter_correction k n hn c z t)]
  exact firstValuation_approximate_center_distance_sq k n hn c z z.ne_zero

theorem first_center_root_distance (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (a : FirstExtension k n)
    (ha : (centerPolynomial n
      (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))).IsRoot a) :
    ∃ z : (SuzukiField n)ˣ, firstValuation k n (a - firstConstants k n c z) ^ 2 =
      (firstValuation k n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)))⁻¹ := by
  obtain ⟨⟨z, t⟩, rfl⟩ := first_center_roots_exhausted k n hn c a ha
  exact ⟨z, firstClusterCenter_distance_sq k n hn c z t⟩

theorem firstClusterCenter_near_label (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : (SuzukiField n)ˣ) (t : {t : SuzukiField n // V n t = 0}) :
    firstValuation k n (firstClusterCenter k n hn c z t - firstConstants k n c z) < 1 := by
  apply (firstResidueProjection_eq_iff k n (firstClusterCenterIntegral k n hn c z t)
    (firstConstantIntegralMap k n (c z))).mp
  rw [firstClusterCenter_residue, firstResidueProjection_constant]

theorem firstClusterCenter_label_unique (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z w : (SuzukiField n)ˣ) (t : {t : SuzukiField n // V n t = 0})
    (hw : firstValuation k n (firstClusterCenter k n hn c z t - firstConstants k n c w) < 1) :
    z = w := by
  apply Units.ext
  apply c.injective
  have hh := (firstResidueProjection_eq_iff k n (firstClusterCenterIntegral k n hn c z t)
    (firstConstantIntegralMap k n (c w))).mpr hw
  simpa only [firstClusterCenter_residue, firstResidueProjection_constant] using hh

omit [IsAlgClosed k] in
abbrev FirstCenterCluster (c : SuzukiField n →+* k) (z : (SuzukiField n)ˣ) :=
  {a : FirstExtension k n //
    (centerPolynomial n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))).IsRoot a ∧
      firstValuation k n (a - firstConstants k n c z) < 1}

noncomputable def firstClusterRootMap (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : (SuzukiField n)ˣ) : {t : SuzukiField n // V n t = 0} → FirstCenterCluster k n c z := fun t =>
  ⟨firstClusterCenter k n hn c z t,
    firstClusterCenter_isRoot k n hn c z t, firstClusterCenter_near_label k n hn c z t⟩

theorem firstClusterRootMap_bijective (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : (SuzukiField n)ˣ) : Function.Bijective (firstClusterRootMap k n hn c z) := by
  constructor
  · intro t u heq
    have hh : (z, t) = (z, u) := firstClusterCenter_injective k n hn c (congrArg Subtype.val heq)
    exact congrArg Prod.snd hh
  · intro a
    obtain ⟨⟨w, t⟩, heq⟩ := first_center_roots_exhausted k n hn c a a.property.1
    have hw : w = z := firstClusterCenter_label_unique k n hn c w z t (by rw [heq]; exact a.property.2)
    subst w
    exact ⟨t, Subtype.ext heq⟩

theorem first_center_cluster_count (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (z : (SuzukiField n)ˣ) : Nat.card (FirstCenterCluster k n c z) = h n ^ 2 := by
  rw [← Nat.card_eq_of_bijective _ (firstClusterRootMap_bijective k n hn c z), V_roots_card]

theorem first_center_root_cluster_unique (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (a : FirstExtension k n)
    (ha : (centerPolynomial n
      (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))).IsRoot a) :
    ∃! z : (SuzukiField n)ˣ, firstValuation k n (a - firstConstants k n c z) < 1 := by
  obtain ⟨⟨z, t⟩, rfl⟩ := first_center_roots_exhausted k n hn c a ha
  exact ⟨z, firstClusterCenter_near_label k n hn c z t,
    fun w hw => (firstClusterCenter_label_unique k n hn c z w t hw).symm⟩

theorem centerPolynomial_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (m : ℕ) (s : A) :
    (centerPolynomial m s).map f = centerPolynomial m (f s) := by
  simp only [centerPolynomial, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, polynomial_map_V, Polynomial.map_C, _root_.map_pow]

theorem first_center_polynomial_base_splits (hn : 1 ≤ n) (c : SuzukiField n →+* k) :
    ((centerPolynomial n (localS k)).map
      (algebraMap (LaurentSeries k) (FirstExtension k n))).Splits := by
  rw [centerPolynomial_map]
  exact first_center_polynomial_splits k n hn c

theorem geometric_center_polynomial_splits (hn : 1 ≤ n) :
    ((centerPolynomial n (localS GeometricConstants)).map
      (algebraMap GeometricLocalField (FirstExtension GeometricConstants n))).Splits :=
  first_center_polynomial_base_splits GeometricConstants n hn (geometricFiniteEmbedding n)

end Suzuki
