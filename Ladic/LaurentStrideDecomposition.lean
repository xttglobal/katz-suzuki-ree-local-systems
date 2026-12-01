/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/- Decomposition of a Laurent series into its residue classes of
exponents. This constructs every component series and the substitution T
↦ U^d, for identifying a tame Laurent subfield. -/
noncomputable section
namespace Ladic
open scoped BigOperators
set_option autoImplicit false
variable {K : Type*} [CommRing K]

def laurentStrideScale (d : ℕ) (hd : 0 < d) : LaurentSeries K →+* LaurentSeries K :=
  HahnSeries.embDomainRingHom
    ({ toFun := fun j : ℤ => (d : ℤ) * j
       map_zero' := mul_zero _
       map_add' := fun j k => mul_add _ j k } : ℤ →+ ℤ)
    (fun j k h => mul_left_cancel₀ (by exact_mod_cast hd.ne') h)
    (fun j k => mul_le_mul_iff_of_pos_left (by exact_mod_cast hd : (0 : ℤ) < d))

theorem laurentStrideScale_C (d : ℕ) (hd : 0 < d) (a : K) :
    laurentStrideScale d hd (HahnSeries.C a) = HahnSeries.C a :=
  HahnSeries.embDomainRingHom_C

theorem laurentStrideScale_single (d : ℕ) (hd : 0 < d) (j : ℤ) (a : K) :
    laurentStrideScale d hd (HahnSeries.single j a) = HahnSeries.single ((d : ℤ) * j) a :=
  HahnSeries.embDomain_single

def laurentStridePart (d : ℕ) (hd : 0 < d) (i : ℤ) (x : LaurentSeries K) :
    LaurentSeries K where
  coeff j := x.coeff ((d : ℤ) * j + i)
  isPWO_support' := by
    apply Set.isPWO_iff_exists_monotone_subseq.mpr
    intro f hf
    obtain ⟨g, hg⟩ := x.isPWO_support.exists_monotone_subseq
      (f := fun j => (d : ℤ) * f j + i) hf
    refine ⟨g, ?_⟩
    intro a b hab
    have hh := hg hab
    change (d : ℤ) * f (g a) + i ≤ (d : ℤ) * f (g b) + i at hh
    change f (g a) ≤ f (g b)
    exact (mul_le_mul_iff_of_pos_left (by exact_mod_cast hd : (0 : ℤ) < d)).mp
      ((add_le_add_iff_right i).mp hh)

theorem laurentStridePart_coeff (d : ℕ) (hd : 0 < d) (i j : ℤ) (x : LaurentSeries K) :
    (laurentStridePart d hd i x).coeff j = x.coeff ((d : ℤ) * j + i) := rfl

theorem laurentStridePart_scaled_coeff (d : ℕ) (hd : 0 < d)
    (i k : ℤ) (x : LaurentSeries K) :
    (HahnSeries.single i (1 : K) *
      laurentStrideScale d hd (laurentStridePart d hd i x)).coeff k =
        if (d : ℤ) ∣ k - i then x.coeff k else 0 := by
  classical
  rw [HahnSeries.coeff_single_mul, one_mul]
  by_cases hdiv : (d : ℤ) ∣ k - i
  · rw [if_pos hdiv]
    obtain ⟨j, hj⟩ := hdiv
    rw [hj]
    change (HahnSeries.embDomain _ (laurentStridePart d hd i x)).coeff ((d : ℤ) * j) = _
    have hh : (laurentStrideScale d hd (laurentStridePart d hd i x)).coeff
        ((d : ℤ) * j) = (laurentStridePart d hd i x).coeff j :=
      HahnSeries.embDomain_coeff
    exact hh.trans (by
      change x.coeff ((d : ℤ) * j + i) = x.coeff k
      congr 1
      omega)
  · rw [if_neg hdiv]
    change (HahnSeries.embDomain _ (laurentStridePart d hd i x)).coeff (k - i) = 0
    apply HahnSeries.embDomain_notin_range
    rintro ⟨j, hj⟩
    exact hdiv ⟨j, hj.symm⟩

theorem laurentStrideDecomposition (d : ℕ) (hd : 0 < d) (x : LaurentSeries K) :
    (∑ i : Fin d, HahnSeries.single (i.val : ℤ) (1 : K) *
      laurentStrideScale d hd (laurentStridePart d hd (i.val : ℤ) x)) = x := by
  classical
  apply HahnSeries.ext
  funext k
  rw [HahnSeries.coeff_sum]
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hr0 := Int.emod_nonneg k hd'.ne'
  have hrlt := Int.emod_lt_of_pos k hd'
  let i : Fin d := ⟨(k % (d : ℤ)).toNat, by omega⟩
  have hi : (i.val : ℤ) = k % (d : ℤ) := Int.toNat_of_nonneg hr0
  have hdiv : (d : ℤ) ∣ k - (i.val : ℤ) := by
    apply Int.modEq_iff_dvd.mp
    change (i.val : ℤ) % (d : ℤ) = k % (d : ℤ)
    rw [hi, Int.emod_emod]
  rw [Finset.sum_eq_single i]
  · rw [laurentStridePart_scaled_coeff, if_pos hdiv]
  · intro j _ hji
    rw [laurentStridePart_scaled_coeff]
    apply if_neg
    intro hj
    have hjmod := (Int.modEq_iff_dvd.mpr hj)
    change (j.val : ℤ) % (d : ℤ) = k % (d : ℤ) at hjmod
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg j.val)
      (by exact_mod_cast j.isLt), ← hi] at hjmod
    apply hji
    apply Fin.ext
    exact_mod_cast hjmod
  · simp

end Ladic
