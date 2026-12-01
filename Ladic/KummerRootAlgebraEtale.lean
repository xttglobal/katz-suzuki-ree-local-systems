/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerRootAlgebra
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

/-! A standard étale presentation of the Kummer root algebra. The
displayed Bézout identity uses precisely that a and n are units; no
field, characteristic, or étaleness assumption replaces the proof. This
is the classical root-cover argument of Kummer theory. -/

namespace Ladic
open Polynomial
variable {R : Type*} [CommRing R]

def kummerRootEtalePair (n : ℕ) (hn : 0 < n) (a : Rˣ)
    (hnUnit : IsUnit (n : R)) : StandardEtalePair R where
  f := kummerRootPolynomial n a
  monic_f := kummerRootPolynomial_monic n hn a
  g := 1
  cond := ⟨C (↑hnUnit.unit⁻¹ : R) * C (↑a⁻¹ : R) * X, -C (↑a⁻¹ : R), 0, by
    have hN : C (n : R) * C (↑hnUnit.unit⁻¹ : R) = (1 : R[X]) := by
      have hNunit : (n : R) * (↑hnUnit.unit⁻¹ : R) = 1 := by
        exact hnUnit.mul_val_inv
      rw [← map_mul, hNunit, map_one]
    have ha : C (a : R) * C (↑a⁻¹ : R) = (1 : R[X]) := by
      rw [← map_mul]
      simp
    change (kummerRootPolynomial n a).derivative *
        (C (↑hnUnit.unit⁻¹ : R) * C (↑a⁻¹ : R) * X) +
      kummerRootPolynomial n a * (-C (↑a⁻¹ : R)) = 1
    calc
      _ = ((kummerRootPolynomial n a).derivative * X) *
          (C (↑hnUnit.unit⁻¹ : R) * C (↑a⁻¹ : R)) -
          kummerRootPolynomial n a * C (↑a⁻¹ : R) := by ring
      _ = ((C (n : R) * C (↑hnUnit.unit⁻¹ : R)) * X ^ n -
          kummerRootPolynomial n a) * C (↑a⁻¹ : R) := by
        rw [kummerRootPolynomial_derivative_mul_X n hn a]
        ring
      _ = C (a : R) * C (↑a⁻¹ : R) := by
        rw [hN]
        simp [kummerRootPolynomial]
      _ = 1 := ha⟩

/-- The standard étale presentation is isomorphic to the original
AdjoinRoot quotient, not merely to an auxiliary replacement algebra. -/
def kummerRootStandardEtaleEquiv (n : ℕ) (hn : 0 < n) (a : Rˣ)
    (hnUnit : IsUnit (n : R)) :
    (kummerRootEtalePair n hn a hnUnit).Ring ≃ₐ[R] KummerRootAlgebra n a := by
  let P := kummerRootEtalePair n hn a hnUnit
  have hx : P.HasMap (kummerRootGenerator n a) := by
    constructor
    · change (kummerRootPolynomial n a).eval₂
        (algebraMap R (KummerRootAlgebra n a)) (kummerRootGenerator n a) = 0
      rw [kummerRootPolynomial_eval₂, kummerRootGenerator_equation, sub_self]
    · change IsUnit (aeval (kummerRootGenerator n a) (1 : R[X]))
      simp
  let f : P.Ring →ₐ[R] KummerRootAlgebra n a := P.lift (kummerRootGenerator n a) hx
  let g : KummerRootAlgebra n a →ₐ[R] P.Ring :=
    AdjoinRoot.liftAlgHom (kummerRootPolynomial n a) (Algebra.ofId R P.Ring) P.X P.hasMap_X.1
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AdjoinRoot.algHom_ext
    simp [f, g, kummerRootGenerator]
  · apply P.hom_ext
    simp [f, g, kummerRootGenerator]
    rfl

/-- Adjoining an n-th root of a unit is étale when n is a unit. -/
theorem kummerRootAlgebra_etale (n : ℕ) (hn : 0 < n) (a : Rˣ)
    (hnUnit : IsUnit (n : R)) : Algebra.Etale R (KummerRootAlgebra n a) :=
  Algebra.Etale.of_equiv (kummerRootStandardEtaleEquiv n hn a hnUnit)

end Ladic
