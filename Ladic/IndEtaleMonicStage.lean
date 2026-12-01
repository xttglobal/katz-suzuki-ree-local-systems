/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleStageFactorization
public import Mathlib.Algebra.Polynomial.Lifts

@[expose] public section
open CategoryTheory CategoryTheory.Limits Polynomial
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Every monic polynomial over an ind-étale algebra descends to a monic
polynomial at an étale stage. Finite presentation collects its coefficients. -/
theorem indEtale_monic_stage (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    (hB : IsIndEtale R B) (p : B[X]) (hp : p.Monic) :
    ∃ (A : CommAlgCat.{u} R), Algebra.Etale R A ∧
      ∃ (f : A →ₐ[R] B) (q : A[X]), q.Monic ∧ q.map f.toRingHom = p := by
  let C := MvPolynomial (Fin (p.natDegree + 1)) R
  let c : C →ₐ[R] B := MvPolynomial.aeval (fun i => p.coeff i.val)
  obtain ⟨A, hA, g, f, hgf, _⟩ := indEtale_factor_killing R B hB
    (CommAlgCat.of R C) (CommAlgCat.ofHom c) 0 c.map_zero
  have hl : p ∈ Polynomial.lifts f.hom.toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n < p.natDegree + 1
    · refine ⟨g.hom (MvPolynomial.X ⟨n, hn⟩), ?_⟩
      have hh := congrArg (fun t : CommAlgCat.of R C ⟶ CommAlgCat.of R B =>
        t.hom (MvPolynomial.X ⟨n, hn⟩)) hgf
      change f.hom (g.hom (MvPolynomial.X ⟨n, hn⟩)) = c (MvPolynomial.X ⟨n, hn⟩) at hh
      exact hh.trans (MvPolynomial.aeval_X _ _)
    · refine ⟨0, ?_⟩
      rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
  obtain ⟨q, hq, _, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hp
  exact ⟨A, hA, f.hom, q, hqm, hq⟩

end Ladic
