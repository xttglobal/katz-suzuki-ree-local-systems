/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrimeASZeroSplitting

@[expose] public section

/-! # A chosen Artin–Schreier solution splits the algebra
Translation by a solution identifies the algebra with the zero-parameter
algebra. Its factors are indexed by the prime-field translations.
-/

namespace Ladic
variable (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [Nontrivial A] [CharP A p]

noncomputable def primeASSolutionForward (a z : A) (hz : z^p - z = a) :
    PrimeASAlgebra p a →ₐ[A] PrimeASAlgebra p (0 : A) :=
  primeASLift p a (primeASGenerator p 0 + algebraMap A _ z) (by
    rw [add_pow_char, ← map_pow]
    have h := primeASGenerator_equation p (0 : A)
    rw [map_zero] at h
    have h' := congrArg (algebraMap A (PrimeASAlgebra p (0 : A))) hz
    rw [map_sub] at h'
    linear_combination h + h')

noncomputable def primeASSolutionBackward (a z : A) (hz : z^p - z = a) :
    PrimeASAlgebra p (0 : A) →ₐ[A] PrimeASAlgebra p a :=
  primeASLift p 0 (primeASGenerator p a - algebraMap A _ z) (by
    rw [sub_pow_char, ← map_pow, map_zero]
    have h' := congrArg (algebraMap A (PrimeASAlgebra p a)) hz
    rw [map_sub] at h'
    linear_combination primeASGenerator_equation p a - h')

theorem primeASSolutionForward_generator (a z : A) (hz : z^p - z = a) :
    primeASSolutionForward p a z hz (primeASGenerator p a) =
      primeASGenerator p 0 + algebraMap A _ z := primeASLift_generator p a _ _

theorem primeASSolutionBackward_generator (a z : A) (hz : z^p - z = a) :
    primeASSolutionBackward p a z hz (primeASGenerator p 0) =
      primeASGenerator p a - algebraMap A _ z := primeASLift_generator p 0 _ _

noncomputable def primeASSolutionTranslation (a z : A) (hz : z^p - z = a) :
    PrimeASAlgebra p a ≃ₐ[A] PrimeASAlgebra p (0 : A) :=
  AlgEquiv.ofAlgHom (primeASSolutionForward p a z hz) (primeASSolutionBackward p a z hz)
    (by
      apply primeASAlgebra_hom_ext
      change primeASSolutionForward p a z hz
        (primeASSolutionBackward p a z hz (primeASGenerator p 0)) = _
      rw [primeASSolutionBackward_generator, map_sub, primeASSolutionForward_generator,
        AlgHom.commutes]
      exact add_sub_cancel_right _ _)
    (by
      apply primeASAlgebra_hom_ext
      change primeASSolutionBackward p a z hz
        (primeASSolutionForward p a z hz (primeASGenerator p a)) = _
      rw [primeASSolutionForward_generator, map_add, primeASSolutionBackward_generator,
        AlgHom.commutes]
      exact sub_add_cancel _ _)

noncomputable def primeASSolutionEquiv (a z : A) (hz : z^p - z = a) :
    PrimeASAlgebra p a ≃ₐ[A] (ZMod p → A) := by
  letI : Algebra (ZMod p) A := ZMod.algebra A p
  exact (primeASSolutionTranslation p a z hz).trans (primeASZeroEquiv p A)

theorem primeASSolutionEquiv_generator (a z : A) (hz : z^p - z = a) (c : ZMod p) :
    primeASSolutionEquiv p a z hz (primeASGenerator p a) c = z + primeASConstant p c := by
  letI : Algebra (ZMod p) A := ZMod.algebra A p
  change primeASZeroEquiv p A
    (primeASSolutionForward p a z hz (primeASGenerator p a)) c = _
  rw [primeASSolutionForward_generator, map_add, AlgEquiv.commutes]
  change primeASZeroEquiv p A (primeASGenerator p 0) c + z = _
  rw [primeASZeroEquiv_generator, add_comm]

end Ladic
