/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SuzukiQuadraticLaurentTails
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The h overlap classes v/u..,v/u^h span Suzuki residue-curve
structural H¹. This is an upper bound from proved chart boundaries;
equality requires the independent coefficient projection. -/
noncomputable section
namespace Suzuki
open Polynomial LaurentPolynomial Ladic
variable {K : Type} [Field K] (n : ℕ)

def quadraticCechGapFamily : Fin (h n) → QuadraticCechQuotient (K := K) n :=
  fun i => (quadraticCechSubmodule (K := K) n).mkQ
    ((T (-((i.val + 1 : ℕ) : ℤ)) : LaurentPolynomial K) • quadraticLaurentBasisTwo (K := K) n 1)

theorem quadraticCechGapFamily_span :
    Submodule.span K (Set.range (quadraticCechGapFamily (K := K) n)) = ⊤ := by
  let L := quadraticCechSubmodule (K := K) n
  let b := quadraticLaurentBasisTwo (K := K) n
  let gaps : Fin (h n) → (QuadraticAffineOverlap K n ⧸ L) := fun i =>
    L.mkQ ((T (-((i.val + 1 : ℕ) : ℤ)) : LaurentPolynomial K) • b 1)
  change Submodule.span K (Set.range gaps) = ⊤
  let W := Submodule.span K (Set.range gaps)
  have hT (i : Fin 2) (z : ℤ) : L.mkQ ((T z : LaurentPolynomial K) • b i) ∈ W := by
    cases z with
    | ofNat m =>
      have hz : L.mkQ ((T (m : ℤ) : LaurentPolynomial K) • b i) = 0 :=
        (Submodule.Quotient.mk_eq_zero L).2 (quadraticLaurentPositiveTail (K := K) n i m)
      exact hz.symm ▸ W.zero_mem
    | negSucc m =>
      change L.mkQ ((T (-((m + 1 : ℕ) : ℤ)) : LaurentPolynomial K) • b i) ∈ W
      fin_cases i
      · have hz : L.mkQ ((T (-((m + 1 : ℕ) : ℤ)) : LaurentPolynomial K) • b 0) = 0 :=
          (Submodule.Quotient.mk_eq_zero L).2 (quadraticLaurentConstantNegativeTail (K := K) n (m+1))
        exact hz.symm ▸ W.zero_mem
      · by_cases hm : m < h n
        · exact Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
        · have hz : L.mkQ ((T (-((m + 1 : ℕ) : ℤ)) : LaurentPolynomial K) • b 1) = 0 :=
            (Submodule.Quotient.mk_eq_zero L).2 (quadraticLaurentVNegativeTail (K := K) n (m+1) (by omega))
          exact hz.symm ▸ W.zero_mem
  have hpoly (i : Fin 2) (p : LaurentPolynomial K) : L.mkQ (p • b i) ∈ W := by
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [add_smul, map_add]
      exact W.add_mem hp hq
    | C_mul_T z a =>
      rw [mul_smul, LaurentPolynomial.C_eq_algebraMap, algebraMap_smul, map_smul]
      exact W.smul_mem a (hT i z)
  have hspan (x : QuadraticAffineOverlap K n)
      (hx : x ∈ Submodule.span (LaurentPolynomial K) (Set.range b)) :
      ∀ p : LaurentPolynomial K, L.mkQ (p • x) ∈ W := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hpoly i
    | zero =>
      intro p
      simpa only [smul_zero, map_zero] using W.zero_mem
    | add x y hx hy ihx ihy =>
      intro p
      rw [smul_add, map_add]
      exact W.add_mem (ihx p) (ihy p)
    | smul a x hx ih =>
      intro p
      rw [← mul_smul]
      exact ih (p*a)
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := L.mkQ_surjective x
  have hy : y ∈ Submodule.span (LaurentPolynomial K) (Set.range b) := by
    rw [b.span_eq]
    trivial
  simpa only [one_smul] using hspan y hy (1 : LaurentPolynomial K)

theorem quadraticCechQuotient_finrank_le :
    Module.finrank K (QuadraticCechQuotient (K := K) n) ≤ h n := by
  have hs := (span_range_eq_top_iff_surjective_fintypeLinearCombination
    (R := K) (v := quadraticCechGapFamily (K := K) n)).mp (quadraticCechGapFamily_span (K := K) n)
  have hdim := LinearMap.finrank_le_finrank_of_surjective hs
  simpa using hdim

theorem quadraticCoherentHOne_finrank_le :
    Module.finrank K (QuadraticCoherentHOne (K := K) n) ≤ h n := by
  rw [← (quadraticCechHOneLinearEquiv (K := K) n).finrank_eq]
  exact quadraticCechQuotient_finrank_le (K := K) n

end Suzuki
