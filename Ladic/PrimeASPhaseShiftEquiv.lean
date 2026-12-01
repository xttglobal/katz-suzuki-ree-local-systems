/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.PrimeASTorsorAlgebra

/- A coboundary translation identifies the two prime-AS algebras and
commutes with the original prime-field deck action. -/
noncomputable section
namespace Ladic
variable (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A]
  [Nontrivial A] [CharP A p]

def primeASPhaseShiftForward (f g z : A) (hz : z ^ p - z = f - g) :
    PrimeASAlgebra p f →ₐ[A] PrimeASAlgebra p g :=
  primeASLift p f (primeASGenerator p g + algebraMap A _ z) (by
    have hg := primeASGenerator_equation p g
    have hs := congrArg (algebraMap A (PrimeASAlgebra p g)) hz
    simp only [map_sub, map_pow] at hs
    rw [add_pow_char]
    linear_combination hg + hs)

def primeASPhaseShiftBackward (f g z : A) (hz : z ^ p - z = f - g) :
    PrimeASAlgebra p g →ₐ[A] PrimeASAlgebra p f :=
  primeASLift p g (primeASGenerator p f - algebraMap A _ z) (by
    have hf := primeASGenerator_equation p f
    have hs := congrArg (algebraMap A (PrimeASAlgebra p f)) hz
    simp only [map_sub, map_pow] at hs
    rw [sub_pow_char]
    linear_combination hf - hs)

theorem primeASPhaseShiftForward_generator (f g z : A) (hz : z ^ p - z = f - g) :
    primeASPhaseShiftForward p f g z hz (primeASGenerator p f) =
      primeASGenerator p g + algebraMap A _ z := primeASLift_generator p f _ _

theorem primeASPhaseShiftBackward_generator (f g z : A) (hz : z ^ p - z = f - g) :
    primeASPhaseShiftBackward p f g z hz (primeASGenerator p g) =
      primeASGenerator p f - algebraMap A _ z := primeASLift_generator p g _ _

def primeASPhaseShiftEquiv (f g z : A) (hz : z ^ p - z = f - g) :
    PrimeASAlgebra p f ≃ₐ[A] PrimeASAlgebra p g :=
  AlgEquiv.ofAlgHom (primeASPhaseShiftForward p f g z hz)
    (primeASPhaseShiftBackward p f g z hz)
    (by
      apply primeASAlgebra_hom_ext
      change primeASPhaseShiftForward p f g z hz
        (primeASPhaseShiftBackward p f g z hz (primeASGenerator p g)) = _
      rw [primeASPhaseShiftBackward_generator, map_sub, primeASPhaseShiftForward_generator,
        AlgHom.commutes]
      exact add_sub_cancel_right _ _)
    (by
      apply primeASAlgebra_hom_ext
      change primeASPhaseShiftBackward p f g z hz
        (primeASPhaseShiftForward p f g z hz (primeASGenerator p f)) = _
      rw [primeASPhaseShiftForward_generator, map_add, primeASPhaseShiftBackward_generator,
        AlgHom.commutes]
      exact sub_add_cancel _ _)

theorem primeASPhaseShiftForward_deck (f g z : A) (hz : z ^ p - z = f - g)
    (c : ZMod p) :
    (primeASPhaseShiftForward p f g z hz).comp (primeASDeck p f c) =
      (primeASDeck p g c).comp (primeASPhaseShiftForward p f g z hz) := by
  apply primeASAlgebra_hom_ext
  change primeASPhaseShiftForward p f g z hz
    (primeASDeck p f c (primeASGenerator p f)) =
      primeASDeck p g c (primeASPhaseShiftForward p f g z hz (primeASGenerator p f))
  simp only [primeASDeck_generator, map_add, primeASPhaseShiftForward_generator,
    AlgHom.commutes]
  abel

end Ladic
