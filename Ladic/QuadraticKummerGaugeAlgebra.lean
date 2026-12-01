/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.QuadraticKummerDeck
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

/-! # Square-unit equivalence of quadratic Kummer character sheaves

The coordinate change y ↦ b*y identifies y²=a*b² with y²=a and commutes with
the sign action. The associated sign character sheaves therefore agree. This
is standard Kummer equivalence, used in the Ree descent because e is odd.
Source: the quadratic factor in Katz 2019, §3, and the descent formulas of
the paper, §1.
-/

namespace Ladic

variable {A : Type} [CommRing A] [Nontrivial A]

noncomputable def quadraticKummerGaugeForward (a b : Aˣ) :
    QuadraticKummerAlgebra (↑(a * b^2) : A) →ₐ[A] QuadraticKummerAlgebra (a : A) :=
  quadraticKummerLift _
    (algebraMap A _ (b : A) * quadraticKummerGenerator (a : A)) (by
      rw [mul_pow, quadraticKummerGenerator_equation, ← map_pow, ← map_mul]
      congr 1
      change (b : A)^2 * (a : A) = (a : A) * (b : A)^2
      ring)

noncomputable def quadraticKummerGaugeBackward (a b : Aˣ) :
    QuadraticKummerAlgebra (a : A) →ₐ[A] QuadraticKummerAlgebra (↑(a * b^2) : A) :=
  quadraticKummerLift _
    (algebraMap A _ (↑b⁻¹ : A) * quadraticKummerGenerator (↑(a * b^2) : A)) (by
      rw [mul_pow, quadraticKummerGenerator_equation, ← map_pow, ← map_mul]
      congr 1
      change (↑b⁻¹ : A)^2 * ((a : A) * (b : A)^2) = (a : A)
      calc
        _ = (a : A) * ((↑b⁻¹ : A) * (b : A))^2 := by ring
        _ = (a : A) := by simp)

theorem quadraticKummerGaugeForward_generator (a b : Aˣ) :
    quadraticKummerGaugeForward a b (quadraticKummerGenerator (↑(a * b^2) : A)) =
      algebraMap A _ (b : A) * quadraticKummerGenerator (a : A) :=
  quadraticKummerLift_generator _ _ _

theorem quadraticKummerGaugeBackward_generator (a b : Aˣ) :
    quadraticKummerGaugeBackward a b (quadraticKummerGenerator (a : A)) =
      algebraMap A _ (↑b⁻¹ : A) * quadraticKummerGenerator (↑(a * b^2) : A) :=
  quadraticKummerLift_generator _ _ _

noncomputable def quadraticKummerGaugeAlgebraEquiv (a b : Aˣ) :
    QuadraticKummerAlgebra (↑(a * b^2) : A) ≃ₐ[A] QuadraticKummerAlgebra (a : A) :=
  AlgEquiv.ofAlgHom (quadraticKummerGaugeForward a b) (quadraticKummerGaugeBackward a b)
    (by
      apply quadraticKummerAlgebra_hom_ext
      change quadraticKummerGaugeForward a b
        (quadraticKummerGaugeBackward a b (quadraticKummerGenerator (a : A))) = _
      rw [quadraticKummerGaugeBackward_generator, map_mul,
        quadraticKummerGaugeForward_generator, AlgHom.commutes, ← mul_assoc, ← map_mul]
      simp)
    (by
      apply quadraticKummerAlgebra_hom_ext
      change quadraticKummerGaugeBackward a b
        (quadraticKummerGaugeForward a b
          (quadraticKummerGenerator (↑(a * b^2) : A))) = _
      rw [quadraticKummerGaugeForward_generator, map_mul,
        quadraticKummerGaugeBackward_generator, AlgHom.commutes, ← mul_assoc, ← map_mul]
      simp)

theorem quadraticKummerGaugeForward_deck (a b : Aˣ) (d : ℤˣ) :
    (quadraticKummerGaugeForward a b).comp (quadraticKummerDeck (↑(a * b^2) : A) d) =
      (quadraticKummerDeck (a : A) d).comp (quadraticKummerGaugeForward a b) := by
  apply quadraticKummerAlgebra_hom_ext
  change quadraticKummerGaugeForward a b
      (quadraticKummerDeck (↑(a * b^2) : A) d
        (quadraticKummerGenerator (↑(a * b^2) : A))) =
    quadraticKummerDeck (a : A) d
      (quadraticKummerGaugeForward a b (quadraticKummerGenerator (↑(a * b^2) : A)))
  simp only [quadraticKummerDeck_generator, quadraticKummerGaugeForward_generator,
    map_mul, map_intCast, AlgHom.commutes]
  ring

end Ladic
