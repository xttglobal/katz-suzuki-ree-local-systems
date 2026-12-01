/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianEtalePrimeRetraction
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section
open IsLocalRing TensorProduct
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Descending the idempotent of Stacks 00UJ along a henselian retraction
isolates any maximal ideal in a finite algebra. -/
theorem henselian_finite_isolating_idempotent (R : Type u) (S : Type v)
    [CommRing R] [HenselianLocalRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    (M : Ideal S) [M.IsMaximal] :
    ∃ e : S, IsIdempotentElem e ∧ e ∉ M ∧
      ∀ N : Ideal S, N.IsMaximal → e ∉ N → N = M := by
  have hmax (N : Ideal S) [N.IsMaximal] : N.comap (algebraMap R S) = maximalIdeal R :=
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal N)
  haveI : M.LiesOver (maximalIdeal R) := ⟨(hmax M).symm⟩
  obtain ⟨T, _, _, _, P, _, _, e, he, Q, _, _, hQM, heQ, hP, _, hQ⟩ :=
    Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq (maximalIdeal R) M
  obtain ⟨τ, hτ⟩ := henselianLocal_etale_prime_retraction R T P hP
  let t : T ⊗[R] S →ₐ[R] S := Algebra.TensorProduct.lift
    ((Algebra.ofId R S).comp τ) (AlgHom.id R S) (fun _ _ => Commute.all _ _)
  have ht (N : Ideal S) : (N.comap t.toRingHom).comap
      (Algebra.TensorProduct.includeRight : S →ₐ[R] T ⊗[R] S).toRingHom = N := by
    ext s
    simp [t]
  have hover (N : Ideal S) [N.IsMaximal] : (N.comap t.toRingHom).LiesOver P := by
    constructor
    change P = (N.comap t.toRingHom).comap (algebraMap T (T ⊗[R] S))
    rw [← hτ, ← hmax N, Ideal.comap_comap, Ideal.comap_comap]
    congr 1
    ext x
    simp [t, Algebra.TensorProduct.algebraMap_apply]
  haveI := hover M
  have hMQ : M.comap t.toRingHom = Q :=
    Ideal.eq_of_comap_eq_comap_of_bijective_residueFieldMap hP _ _ ((ht M).trans hQM.symm)
  refine ⟨t e, he.map t, ?_, ?_⟩
  · change e ∉ M.comap t.toRingHom
    rwa [hMQ]
  · intro N hN heN
    haveI := hN
    haveI := hover N
    have hnQ := hQ (N.comap t.toRingHom) inferInstance inferInstance heN
    exact (ht N).symm.trans ((congrArg (Ideal.comap
      (Algebra.TensorProduct.includeRight : S →ₐ[R] T ⊗[R] S).toRingHom) hnQ).trans hQM)

end Ladic
