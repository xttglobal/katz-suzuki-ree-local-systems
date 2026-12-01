/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-! Homogeneous evaluation under a common scaling of all coordinates. -/
namespace Ladic
open MvPolynomial
variable {R S σ : Type*} [CommRing R] [CommRing S]

theorem homogeneous_eval₂_rescale (f : R →+* S) (v : σ → S) (t : S)
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) :
    eval₂ f (fun i => t * v i) p = t ^ n * eval₂ f v p := by
  classical
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [hp.degree_eq_sum_deg_support hd]
  simp only [mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  ac_rfl

end Ladic
