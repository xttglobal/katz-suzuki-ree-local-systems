/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Finiteness.Basic

/-! A finite Laurent generating family whose positive and sufficiently negative
translates vanish in a quotient leaves only finitely many middle translates.
The geometric normalization charts must supply both tail hypotheses. -/
@[expose] public noncomputable section
namespace Ladic
open LaurentPolynomial
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V]
  [Module K V] [Module (LaurentPolynomial K) V]
  [IsScalarTower K (LaurentPolynomial K) V]
  {I : Type w} [Fintype I]

def laurentMiddleFamily (L : Submodule K V) (g : I → V) (N : ℕ) :
    I × Fin N → V ⧸ L :=
  fun p => L.mkQ ((T (-(p.2.val : ℤ)) : LaurentPolynomial K) • g p.1)

theorem laurentQuotient_finite_of_two_tails (L : Submodule K V) (g : I → V) (N : ℕ)
    (hgen : Submodule.span (LaurentPolynomial K) (Set.range g) = ⊤)
    (hpos : ∀ (i : I) (m : ℕ), (T (m : ℤ) : LaurentPolynomial K) • g i ∈ L)
    (hneg : ∀ (i : I) (m : ℕ), N ≤ m →
      (T (-(m : ℤ)) : LaurentPolynomial K) • g i ∈ L) :
    Module.Finite K (V ⧸ L) := by
  let W := Submodule.span K (Set.range (laurentMiddleFamily L g N))
  have hT (i : I) (z : ℤ) :
      L.mkQ ((T z : LaurentPolynomial K) • g i) ∈ W := by
    cases z with
    | ofNat m =>
      change L.mkQ ((T (m : ℤ) : LaurentPolynomial K) • g i) ∈ W
      have hz : L.mkQ ((T (m : ℤ) : LaurentPolynomial K) • g i) = 0 :=
        (Submodule.Quotient.mk_eq_zero L).2 (hpos i m)
      rw [hz]
      exact W.zero_mem
    | negSucc m =>
      change L.mkQ ((T (-((m + 1 : ℕ) : ℤ)) : LaurentPolynomial K) • g i) ∈ W
      by_cases hm : m + 1 < N
      · exact Submodule.subset_span ⟨(i, ⟨m + 1, hm⟩), rfl⟩
      · have hz : L.mkQ ((T (-((m + 1 : ℕ) : ℤ)) : LaurentPolynomial K) • g i) = 0 :=
          (Submodule.Quotient.mk_eq_zero L).2 (hneg i (m + 1) (Nat.le_of_not_gt hm))
        rw [hz]
        exact W.zero_mem
  have hpoly (i : I) (p : LaurentPolynomial K) : L.mkQ (p • g i) ∈ W := by
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [add_smul, map_add]
      exact W.add_mem hp hq
    | C_mul_T z a =>
      rw [mul_smul, C_eq_algebraMap, algebraMap_smul, map_smul]
      exact W.smul_mem a (hT i z)
  have hspan (x : V) (hx : x ∈ Submodule.span (LaurentPolynomial K) (Set.range g)) :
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
      exact ih (p * a)
  have htop : W = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y, rfl⟩ := L.mkQ_surjective x
    have hy : y ∈ Submodule.span (LaurentPolynomial K) (Set.range g) := by
      rw [hgen]
      trivial
    simpa only [one_smul] using hspan y hy (1 : LaurentPolynomial K)
  apply Module.Finite.of_fg_top
  exact Submodule.fg_def.mpr
    ⟨Set.range (laurentMiddleFamily L g N), Set.finite_range _, htop⟩

theorem laurentQuotient_finite_of_eventual_tail (L : Submodule K V) (g : I → V)
    (hgen : Submodule.span (LaurentPolynomial K) (Set.range g) = ⊤)
    (hpos : ∀ (i : I) (m : ℕ), (T (m : ℤ) : LaurentPolynomial K) • g i ∈ L)
    (hneg : ∀ i, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (T (-(m : ℤ)) : LaurentPolynomial K) • g i ∈ L) :
    Module.Finite K (V ⧸ L) := by
  classical
  choose bound hbound using hneg
  let N := ∑ i : I, bound i
  have hle (i : I) : bound i ≤ N :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (bound j)) (Finset.mem_univ i)
  exact laurentQuotient_finite_of_two_tails L g N hgen hpos
    (fun i m hm => hbound i m ((hle i).trans hm))

end Ladic
