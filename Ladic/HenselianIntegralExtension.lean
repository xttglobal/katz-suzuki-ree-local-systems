/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianFiniteExtension
public import Mathlib.Algebra.Polynomial.Lifts

@[expose] public section
open IsLocalRing Polynomial
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The henselian assertion of Stacks 092X for arbitrary integral domain
algebras. Each polynomial and initial root descend to a finite subalgebra. -/
theorem henselian_integral_domain_extension (R : Type u) (B : Type v)
    [CommRing R] [HenselianLocalRing R] [CommRing B] [IsDomain B]
    [Algebra R B] [Algebra.IsIntegral R B] : HenselianLocalRing B := by
  classical
  haveI : IsLocalRing B := henselian_integral_domain_isLocalRing R B
  constructor
  intro p hp a₀ h₀ hd
  let s : Finset B := insert a₀ p.coeffs
  let A : Subalgebra R B := Algebra.adjoin R (s : Set B)
  haveI : Module.Finite R A := Algebra.finite_adjoin_of_finite_of_isIntegral
    s.finite_toSet (fun x _ => Algebra.IsIntegral.isIntegral x)
  haveI : IsLocalRing A := henselian_integral_domain_isLocalRing R A
  haveI : HenselianLocalRing A := henselian_finite_local_extension R A
  haveI : Algebra.IsIntegral A B := .tower_top R
  haveI : IsLocalHom (algebraMap A B) := integral_domain_local_map A B
  have ha₀ : a₀ ∈ A := Algebra.subset_adjoin (by simp [s])
  let aA : A := ⟨a₀, ha₀⟩
  have hlifts : p ∈ Polynomial.lifts A.val.toRingHom := by
    apply (Polynomial.lifts_iff_coeffs_subset_range p).mpr
    intro x hx
    have hxA : x ∈ A := Algebra.subset_adjoin (by
      change x ∈ insert a₀ p.coeffs
      exact Finset.mem_insert_of_mem hx)
    exact ⟨⟨x, hxA⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlifts hp
  have heval (f : A[X]) (a : A) :
      algebraMap A B (f.eval a) = (f.map A.val.toRingHom).eval (a : B) := by
    rw [Polynomial.eval_map]
    change A.val.toRingHom (f.eval a) = f.eval₂ A.val.toRingHom (A.val.toRingHom a)
    exact (Polynomial.eval₂_at_apply A.val.toRingHom a).symm
  have hroot : q.eval aA ∈ maximalIdeal A := by
    rw [← maximalIdeal_comap (algebraMap A B)]
    change algebraMap A B (q.eval aA) ∈ maximalIdeal B
    simpa only [heval, hq] using h₀
  have hder : IsUnit (q.derivative.eval aA) := by
    apply IsUnit.of_map (algebraMap A B)
    rw [heval, ← Polynomial.derivative_map, hq]
    exact hd
  obtain ⟨a, ha, hclose⟩ := HenselianLocalRing.is_henselian q hqm aA hroot hder
  refine ⟨(a : B), ?_, ?_⟩
  · change p.eval (a : B) = 0
    rw [← hq, ← heval]
    change algebraMap A B (q.eval a) = 0
    rw [ha, map_zero]
  · rw [← maximalIdeal_comap (algebraMap A B)] at hclose
    change algebraMap A B (a - aA) ∈ maximalIdeal B at hclose
    rw [map_sub] at hclose
    change (a : B) - a₀ ∈ maximalIdeal B at hclose
    exact hclose

end Ladic
