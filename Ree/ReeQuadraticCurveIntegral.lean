/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuadraticPhasePolynomial
public import Ladic.PrimeASCoverCore
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public section

/-! # Integrality of the concrete cubic curve over the quadratic coordinate

The equation of the paper, §1 (the Ree mark and the nearby cycles) is an
Artin–Schreier algebra over K[X]. Its phase has degree 2D, not divisible by
three. A polynomial g³-g has either degree zero or degree divisible by
three, so the monic cubic has no polynomial root. The monic cubic criterion
over the domain K[X] proves irreducibility; unique factorization then proves
the coordinate ring is a domain. Its spectrum is integral and its structural
map to Spec K is smooth.

It supplies the integral affine curve for the later constructions of the
genus, projective completion, stable components and nearby cycles. The
equation and underlying Fourier phase are the standard Artin–Schreier
construction for Katz's phase (Katz 2019, §3); the substitutions are
proved in `Ree.ReeFourierDescent`.
-/

namespace Ree
open Polynomial CategoryTheory AlgebraicGeometry Ladic

variable {K : Type} [Field K] [CharP K 3]

theorem phasePoly_natDegree (n : ℕ) : (phasePoly (k := K) n).natDegree = a n := by
  have hab : 3 * h n + 2 < a n := by
    unfold a
    have := q_gt_one n
    omega
  have hac : 2 * h n + 1 < a n := by
    have := h_pos n
    omega
  have ha1 : 1 < a n := by
    have := h_pos n
    omega
  have hfirst : (X ^ a n - X ^ (3 * h n + 2) : K[X]).natDegree = a n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa only [natDegree_X_pow] using hab),
      natDegree_X_pow]
  have hsecond :
      (X ^ a n - X ^ (3 * h n + 2) - X ^ (2 * h n + 1) : K[X]).natDegree = a n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt
      (by simpa only [natDegree_X_pow, hfirst] using hac), hfirst]
  change (X ^ a n - X ^ (3 * h n + 2) - X ^ (2 * h n + 1) - X : K[X]).natDegree = _
  rw [natDegree_sub_eq_left_of_natDegree_lt
    (by simpa only [natDegree_X, hsecond] using ha1), hsecond]

/-- The cubic-cover phase has degree 2D, with no cancellation at the
leading term and no assumption about the eventual monodromy. -/
theorem quadraticLocalCubicPhase_natDegree (n : ℕ) (s : K) (hs : s ≠ 0) :
    (quadraticLocalCubicPhase n s).natDegree = 2 * D n := by
  have hc : s * (s ^ e n)⁻¹ ≠ 0 :=
    mul_ne_zero hs (inv_ne_zero (pow_ne_zero _ hs))
  have hlead :
      ((phasePoly (k := K) n).comp (C (s * (s ^ e n)⁻¹) * X ^ (2 * e n))).natDegree =
        2 * D n := by
    rw [natDegree_comp, phasePoly_natDegree, natDegree_C_mul hc,
      natDegree_X_pow, D_eq_e_mul_a]
    ring
  have htail : (C (s ^ a n * s⁻¹) * X ^ 2 : K[X]).natDegree ≤ 2 := by
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
  have hD : 1 < D n := by
    rw [D_sub_one]
    have := q_gt_one n
    have : 0 < q n * (q n - 1) := Nat.mul_pos (q_pos n) (by omega)
    omega
  unfold quadraticLocalCubicPhase
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hlead]; omega), hlead]

theorem quadraticLocalCubicPhase_degree_not_dvd_three (n : ℕ) (s : K) (hs : s ≠ 0) :
    ¬ 3 ∣ (quadraticLocalCubicPhase n s).natDegree := by
  rw [quadraticLocalCubicPhase_natDegree n s hs]
  intro hd
  have hz := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.mul_mod, D_mod_three] at hz
  norm_num at hz

/-- Degree obstruction to a polynomial Artin–Schreier solution. -/
theorem polynomial_cubicAS_no_solution (f : K[X]) (hf : 0 < f.natDegree)
    (hthree : ¬ 3 ∣ f.natDegree) (g : K[X]) : g^3 - g ≠ f := by
  intro heq
  by_cases hg : g.natDegree = 0
  · have hdeg : (g^3 - g).natDegree = 0 := by
      rw [eq_C_of_natDegree_eq_zero hg, ← C_pow, ← C_sub, natDegree_C]
    rw [heq] at hdeg
    omega
  · have hlt : g.natDegree < (g^3).natDegree := by
      rw [natDegree_pow]
      omega
    have hdeg : (g^3 - g).natDegree = 3 * g.natDegree := by
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_pow]
    rw [heq] at hdeg
    exact hthree ⟨g.natDegree, hdeg⟩

/-- The monic cubic is irreducible over the polynomial ring K[X], not
merely nonsplit at a selected specialization. -/
theorem quadraticLocalCubicPolynomial_irreducible (n : ℕ) (s : K) (hs : s ≠ 0) :
    Irreducible (primeASPolynomial 3 (quadraticLocalCubicPhase n s)) := by
  classical
  have criterion :=
    (primeASPolynomial_monic 3 (quadraticLocalCubicPhase n s)).irreducible_iff_roots_eq_zero_of_degree_le_three
      (by rw [primeASPolynomial_natDegree]; decide)
      (by rw [primeASPolynomial_natDegree])
  apply criterion.mpr
  apply Multiset.eq_zero_of_forall_notMem
  intro g hg
  have hroot := (Polynomial.mem_roots (primeASPolynomial_monic 3 _).ne_zero).mp hg
  have heq : g^3 - g = quadraticLocalCubicPhase n s := by
    change (primeASPolynomial 3 (quadraticLocalCubicPhase n s)).eval g = 0 at hroot
    simp only [primeASPolynomial, eval_sub, eval_pow, eval_X, eval_C] at hroot
    exact sub_eq_zero.mp hroot
  apply polynomial_cubicAS_no_solution (quadraticLocalCubicPhase n s) _
    (quadraticLocalCubicPhase_degree_not_dvd_three n s hs) g heq
  rw [quadraticLocalCubicPhase_natDegree n s hs]
  have := D_sub_one n
  omega

abbrev QuadraticLocalCurveAlgebra (n : ℕ) (s : K) :=
  PrimeASAlgebra 3 (quadraticLocalCubicPhase n s)

theorem quadraticLocalCurveAlgebra_isDomain (n : ℕ) (s : K) (hs : s ≠ 0) :
    IsDomain (QuadraticLocalCurveAlgebra n s) :=
  AdjoinRoot.isDomain_of_prime (quadraticLocalCubicPolynomial_irreducible n s hs).prime

/-- The affine scheme Y³-Y=P(s^(1-e)X^(2e))+s^(a-1)X². -/
noncomputable abbrev quadraticLocalCurve (n : ℕ) (s : K) : Scheme :=
  Spec (.of (QuadraticLocalCurveAlgebra n s))

noncomputable def quadraticLocalCurveProjection (n : ℕ) (s : K) :
    quadraticLocalCurve n s ⟶ Spec (.of K[X]) :=
  primeASCoverMap 3 (quadraticLocalCubicPhase n s)

noncomputable def quadraticLocalCurveStructure (n : ℕ) (s : K) :
    quadraticLocalCurve n s ⟶ Spec (.of K) :=
  quadraticLocalCurveProjection n s ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X]))

theorem quadraticLocalCurve_isIntegral (n : ℕ) (s : K) (hs : s ≠ 0) :
    IsIntegral (quadraticLocalCurve n s) := by
  letI := quadraticLocalCurveAlgebra_isDomain n s hs
  exact inferInstanceAs (IsIntegral (Spec (.of (QuadraticLocalCurveAlgebra n s))))

theorem quadraticLocalCurve_finite_etale (n : ℕ) (s : K) :
    IsFinite (quadraticLocalCurveProjection n s) ∧
      Etale (quadraticLocalCurveProjection n s) :=
  ⟨inferInstanceAs (IsFinite (primeASCoverMap 3 (quadraticLocalCubicPhase n s))),
    inferInstanceAs (Etale (primeASCoverMap 3 (quadraticLocalCubicPhase n s)))⟩

theorem quadraticLocalCurve_smooth (n : ℕ) (s : K) :
    Smooth (quadraticLocalCurveStructure n s) := by
  letI : Etale (quadraticLocalCurveProjection n s) :=
    (quadraticLocalCurve_finite_etale n s).2
  letI : Smooth (Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X]))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    change (algebraMap K K[X]).Smooth
    exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
  unfold quadraticLocalCurveStructure
  infer_instance

end Ree
