/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.QuadraticKummerOneSplitting

@[expose] public section

/-! # A unit square root splits the quadratic Kummer algebra
Scaling by the chosen root identifies the algebra with the unit-parameter
algebra; the two evaluations are the chosen root and its negative.
-/
namespace Ladic
variable {A : Type*} [CommRing A] [Nontrivial A] [CharP A 3]

noncomputable def quadraticKummerSolutionForward (a : A) (z : Aˣ) (hz : (z : A)^2 = a) :
    QuadraticKummerAlgebra a →ₐ[A] QuadraticKummerAlgebra (1 : A) :=
  quadraticKummerLift a (algebraMap A _ (z : A) * quadraticKummerGenerator (1 : A)) (by
    rw [mul_pow, quadraticKummerGenerator_equation, map_one, mul_one, ← map_pow, hz])

noncomputable def quadraticKummerSolutionBackward (a : A) (z : Aˣ) (hz : (z : A)^2 = a) :
    QuadraticKummerAlgebra (1 : A) →ₐ[A] QuadraticKummerAlgebra a :=
  quadraticKummerLift 1 (algebraMap A _ (↑z⁻¹ : A) * quadraticKummerGenerator a) (by
    rw [mul_pow, quadraticKummerGenerator_equation, ← map_pow, ← map_mul, ← hz, ← mul_pow]
    simp)

omit [Nontrivial A] [CharP A 3] in
theorem quadraticKummerSolutionForward_generator (a : A) (z : Aˣ) (hz : (z : A)^2 = a) :
    quadraticKummerSolutionForward a z hz (quadraticKummerGenerator a) =
      algebraMap A _ (z : A) * quadraticKummerGenerator (1 : A) := quadraticKummerLift_generator a _ _

omit [Nontrivial A] [CharP A 3] in
theorem quadraticKummerSolutionBackward_generator (a : A) (z : Aˣ) (hz : (z : A)^2 = a) :
    quadraticKummerSolutionBackward a z hz (quadraticKummerGenerator (1 : A)) =
      algebraMap A _ (↑z⁻¹ : A) * quadraticKummerGenerator a := quadraticKummerLift_generator 1 _ _

noncomputable def quadraticKummerSolutionScaling (a : A) (z : Aˣ) (hz : (z : A)^2 = a) :
    QuadraticKummerAlgebra a ≃ₐ[A] QuadraticKummerAlgebra (1 : A) :=
  AlgEquiv.ofAlgHom (quadraticKummerSolutionForward a z hz) (quadraticKummerSolutionBackward a z hz)
    (by
      apply quadraticKummerAlgebra_hom_ext
      change quadraticKummerSolutionForward a z hz
        (quadraticKummerSolutionBackward a z hz (quadraticKummerGenerator 1)) = _
      rw [quadraticKummerSolutionBackward_generator, map_mul, AlgHom.commutes,
        quadraticKummerSolutionForward_generator, ← mul_assoc, ← map_mul]
      simp)
    (by
      apply quadraticKummerAlgebra_hom_ext
      change quadraticKummerSolutionBackward a z hz
        (quadraticKummerSolutionForward a z hz (quadraticKummerGenerator a)) = _
      rw [quadraticKummerSolutionForward_generator, map_mul, AlgHom.commutes,
        quadraticKummerSolutionBackward_generator, ← mul_assoc, ← map_mul]
      simp)

noncomputable def quadraticKummerSolutionEquiv (a : A) (z : Aˣ) (hz : (z : A)^2 = a) :
    QuadraticKummerAlgebra a ≃ₐ[A] (ℤˣ → A) := by
  letI : Algebra (ZMod 3) A := ZMod.algebra A 3
  exact (quadraticKummerSolutionScaling a z hz).trans (quadraticKummerOneEquiv A)

omit [Nontrivial A] in
theorem quadraticKummerSolutionEquiv_generator (a : A) (z : Aˣ) (hz : (z : A)^2 = a) (u : ℤˣ) :
    quadraticKummerSolutionEquiv a z hz (quadraticKummerGenerator a) u = (z : A) * (u : ℤ) := by
  letI : Algebra (ZMod 3) A := ZMod.algebra A 3
  change quadraticKummerOneEquiv A
    (quadraticKummerSolutionForward a z hz (quadraticKummerGenerator a)) u = _
  rw [quadraticKummerSolutionForward_generator, map_mul, AlgEquiv.commutes]
  change (z : A) * quadraticKummerOneEquiv A (quadraticKummerGenerator 1) u = _
  rw [quadraticKummerOneEquiv_generator]
end Ladic
