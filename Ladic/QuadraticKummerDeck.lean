/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.QuadraticKummerAlgebra
public import Mathlib.Data.Int.Order.Units
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The sign deck action on the quadratic Kummer algebra
The acting group is the two-element group of integer units.
-/
namespace Ladic
variable {A : Type*} [CommRing A] [Nontrivial A]

omit [Nontrivial A] in
theorem quadraticSign_sq (u : ℤˣ) : ((u : ℤ) : A)^2 = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

noncomputable def quadraticKummerDeck (a : A) (u : ℤˣ) :
    QuadraticKummerAlgebra a →ₐ[A] QuadraticKummerAlgebra a :=
  quadraticKummerLift a (((u : ℤ) : QuadraticKummerAlgebra a) * quadraticKummerGenerator a) (by
    rw [mul_pow, quadraticSign_sq, one_mul, quadraticKummerGenerator_equation])

omit [Nontrivial A] in
theorem quadraticKummerDeck_generator (a : A) (u : ℤˣ) :
    quadraticKummerDeck a u (quadraticKummerGenerator a) =
      ((u : ℤ) : QuadraticKummerAlgebra a) * quadraticKummerGenerator a :=
  quadraticKummerLift_generator a _ _

omit [Nontrivial A] in
theorem quadraticKummerDeck_one (a : A) :
    quadraticKummerDeck a 1 = AlgHom.id A (QuadraticKummerAlgebra a) := by
  apply quadraticKummerAlgebra_hom_ext
  simp [quadraticKummerDeck_generator]

omit [Nontrivial A] in
theorem quadraticKummerDeck_mul (a : A) (u v : ℤˣ) :
    quadraticKummerDeck a (u*v) = (quadraticKummerDeck a u).comp (quadraticKummerDeck a v) := by
  apply quadraticKummerAlgebra_hom_ext
  change quadraticKummerDeck a (u*v) (quadraticKummerGenerator a) =
    quadraticKummerDeck a u (quadraticKummerDeck a v (quadraticKummerGenerator a))
  rw [quadraticKummerDeck_generator, quadraticKummerDeck_generator, map_mul, map_intCast,
    quadraticKummerDeck_generator]
  simp only [Units.val_mul, Int.cast_mul]
  ring

noncomputable def quadraticKummerDeckEquiv (a : A) (u : ℤˣ) :
    QuadraticKummerAlgebra a ≃ₐ[A] QuadraticKummerAlgebra a :=
  AlgEquiv.ofAlgHom (quadraticKummerDeck a u) (quadraticKummerDeck a u⁻¹)
    (by rw [← quadraticKummerDeck_mul, mul_inv_cancel, quadraticKummerDeck_one])
    (by rw [← quadraticKummerDeck_mul, inv_mul_cancel, quadraticKummerDeck_one])

noncomputable def quadraticKummerDeckAction (a : A) :
    ℤˣ →* (QuadraticKummerAlgebra a ≃ₐ[A] QuadraticKummerAlgebra a) where
  toFun := quadraticKummerDeckEquiv a
  map_one' := by
    apply AlgEquiv.ext
    intro x
    exact congrArg (fun f : QuadraticKummerAlgebra a →ₐ[A] QuadraticKummerAlgebra a => f x)
      (quadraticKummerDeck_one a)
  map_mul' u v := by
    apply AlgEquiv.ext
    intro x
    exact congrArg (fun f : QuadraticKummerAlgebra a →ₐ[A] QuadraticKummerAlgebra a => f x)
      (quadraticKummerDeck_mul a u v)

end Ladic
