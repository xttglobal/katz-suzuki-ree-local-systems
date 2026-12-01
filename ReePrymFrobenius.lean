/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeTable
import Ree.MatrixGroup
import Mathlib.GroupTheory.Exponent
import Mathlib.LinearAlgebra.Trace

/-! The Frobenius power on both character summands of the Ree Prym. The
calculation starts with Frobenius elements in the finite Ree group.
Application to a Jacobian uses the identification of the quadratic
anti-invariant cohomology with the two unnormalized Katz systems. -/
noncomputable section
namespace Ree.DefiningField
open Module
variable {E : Type*} [Field E]
  {V : Type*} [AddCommGroup V] [Module E V]

theorem ree_frobenius_power (n m : ℕ) (b : E) (hb : b^2 = -3)
    (ρ : ReeMatrixGroup n →* End E V) (g : ReeMatrixGroup n) :
    let M := Monoid.exponent (ReeMatrixGroup n)
    (b ^ ((2*n+1)*m) • ρ g) ^ (4*M) = ((q n : E) ^ (2*m*M)) • (1 : End E V) := by
  intro M
  have order : (ρ g)^M = 1 := by rw [← map_pow, Monoid.pow_exponent_eq_one, map_one]
  have fourth : b^4 = (3:E)^2 := by linear_combination (b^2 - 3)*hb
  have scalar : (b^((2*n+1)*m))^(4*M) = (q n : E)^(2*m*M) := by
    rw [← pow_mul, show ((2*n+1)*m)*(4*M) = 4*((2*n+1)*m*M) by ring,
      pow_mul, fourth, ← pow_mul]
    simp only [q, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    congr 1
    ring
  rw [smul_pow, scalar, Nat.mul_comm 4 M, pow_mul (ρ g) M 4, order, one_pow]

theorem prym_trace_after_extension (n m : ℕ) (φ ψ : AddChar (ZMod 3) ℂ) (hφ : φ ≠ 0) (hψ : ψ ≠ 0)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : ReeMatrixGroup n →* End ℂ V) (σ : ReeMatrixGroup n →* End ℂ W)
    (g h : ReeMatrixGroup n) (rv : finrank ℂ V = D n) (rw' : finrank ℂ W = D n) :
    let M := Monoid.exponent (ReeMatrixGroup n)
    0 - (LinearMap.trace ℂ V ((beta φ ^ ((2*n+1)*m) • ρ g) ^ (4*M)) +
      LinearMap.trace ℂ W ((beta ψ ^ ((2*n+1)*m) • σ h) ^ (4*M))) =
        -2 * (D n : ℂ) * (q n : ℂ) ^ (2*m*M) := by
  dsimp only
  rw [ree_frobenius_power n m _ (beta_sq φ hφ), ree_frobenius_power n m _ (beta_sq ψ hψ),
    map_smul, map_smul, LinearMap.trace_one, LinearMap.trace_one, rv, rw']
  simp only [smul_eq_mul]
  ring

end Ree.DefiningField
