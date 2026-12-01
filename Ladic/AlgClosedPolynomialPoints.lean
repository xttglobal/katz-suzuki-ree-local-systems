/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PolynomialLocalLength
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.FunctionField

/-! Closed affine-line primes over an algebraically closed field and
the nonzero prime underlying a nongeneric point of an open affine chart. -/
@[expose] public noncomputable section
namespace Ladic
open Polynomial AlgebraicGeometry TopologicalSpace

theorem polynomialPrime_eq_point {K : Type*} [Field K] [IsAlgClosed K]
    (I : Ideal K[X]) [I.IsPrime] (hI : I ≠ ⊥) :
    ∃ c : K, I = polynomialPointIdeal c := by
  obtain ⟨p, hp, hIp⟩ := (Ideal.isPrime_iff_of_isPrincipalIdealRing hI).mp inferInstance
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p (ne_of_gt (degree_pos_of_irreducible hp.irreducible))
  letI : I.IsMaximal := (inferInstance : I.IsPrime).isMaximal hI
  refine ⟨c, Ideal.IsMaximal.eq_of_le inferInstance
    (inferInstance : (polynomialPointIdeal c).IsPrime).ne_top ?_⟩
  rw [hIp]
  exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr (dvd_iff_isRoot.mpr hc))

theorem openChart_nonGeneric_prime_ne_bot {R : CommRingCat} [IsDomain R]
    {X : Scheme} [IsIntegral X] (i : Spec R ⟶ X) [IsOpenImmersion i]
    (P : PrimeSpectrum R) (hP : i P ≠ genericPoint X) : P.asIdeal ≠ ⊥ := by
  intro h
  have he : P = (⊥ : PrimeSpectrum R) := PrimeSpectrum.ext h
  have hg := genericPoint_eq_of_isOpenImmersion i
  rw [genericPoint_eq_bot_of_affine] at hg
  exact hP ((congrArg (fun Q => i Q) he).trans hg)

end Ladic
