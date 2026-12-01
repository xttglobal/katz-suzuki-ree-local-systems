/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public noncomputable section

/-! The classical Kummer root algebra R[T]/(Tⁿ-a), for a unit a.
The finite basis and faithful flatness include the zero ring. Numerical
finrank statements require a nontrivial base ring. Étaleness is proved
separately when n is invertible (Stacks Project, Tag 03PK). -/

namespace Ladic
open Polynomial
variable {R : Type*} [CommRing R]

def kummerRootPolynomial (n : ℕ) (a : Rˣ) : R[X] := X ^ n - C (a : R)

theorem kummerRootPolynomial_monic (n : ℕ) (hn : 0 < n) (a : Rˣ) :
    (kummerRootPolynomial n a).Monic :=
  monic_X_pow_sub_C (a : R) (Nat.ne_of_gt hn)

theorem kummerRootPolynomial_natDegree [Nontrivial R] (n : ℕ) (a : Rˣ) :
    (kummerRootPolynomial n a).natDegree = n :=
  natDegree_X_pow_sub_C

theorem kummerRootPolynomial_eval₂ {S : Type*} [CommRing S]
    (f : R →+* S) (n : ℕ) (a : Rˣ) (x : S) :
    (kummerRootPolynomial n a).eval₂ f x = x ^ n - f a := by
  simp [kummerRootPolynomial]

abbrev KummerRootAlgebra (n : ℕ) (a : Rˣ) := AdjoinRoot (kummerRootPolynomial n a)

def kummerRootGenerator (n : ℕ) (a : Rˣ) : KummerRootAlgebra n a :=
  AdjoinRoot.root (kummerRootPolynomial n a)

theorem kummerRootAlgebra_free (n : ℕ) (hn : 0 < n) (a : Rˣ) :
    Module.Free R (KummerRootAlgebra n a) :=
  (kummerRootPolynomial_monic n hn a).free_adjoinRoot

theorem kummerRootAlgebra_finite (n : ℕ) (hn : 0 < n) (a : Rˣ) :
    Module.Finite R (KummerRootAlgebra n a) :=
  (kummerRootPolynomial_monic n hn a).finite_adjoinRoot

/-- A basis indexed by Fin n, including over the zero ring. -/
def kummerRootBasis (n : ℕ) (hn : 0 < n) (a : Rˣ) :
    Module.Basis (Fin n) R (KummerRootAlgebra n a) := by
  classical
  by_cases hR : Nontrivial R
  · letI := hR
    exact (AdjoinRoot.powerBasisAux' (kummerRootPolynomial_monic n hn a)).reindex
      (finCongr (kummerRootPolynomial_natDegree n a))
  · letI : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    letI := Module.subsingleton R (KummerRootAlgebra n a)
    exact Module.Basis.ofRepr
      (Module.subsingletonEquiv R (KummerRootAlgebra n a) (Fin n))

theorem kummerRootAlgebra_finrank [Nontrivial R] (n : ℕ) (hn : 0 < n) (a : Rˣ) :
    Module.finrank R (KummerRootAlgebra n a) = n := by
  rw [(AdjoinRoot.powerBasis' (kummerRootPolynomial_monic n hn a)).finrank]
  exact kummerRootPolynomial_natDegree n a

/-- The positive-length finite basis proves faithful flatness without
assuming either nontriviality of R or nontriviality of the root algebra. -/
theorem kummerRootAlgebra_faithfullyFlat (n : ℕ) (hn : 0 < n) (a : Rˣ) :
    Module.FaithfullyFlat R (KummerRootAlgebra n a) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Module.FaithfullyFlat.of_linearEquiv R (Fin n →₀ R)
    (kummerRootBasis n hn a).repr

theorem kummerRootGenerator_equation (n : ℕ) (a : Rˣ) :
    kummerRootGenerator n a ^ n = algebraMap R (KummerRootAlgebra n a) a := by
  have h := AdjoinRoot.eval₂_root (kummerRootPolynomial n a)
  rw [kummerRootPolynomial_eval₂] at h
  exact sub_eq_zero.mp h

/-- The distinguished root is invertible; its inverse is t^(n-1)/a. -/
def kummerRootUnit (n : ℕ) (hn : 0 < n) (a : Rˣ) : (KummerRootAlgebra n a)ˣ where
  val := kummerRootGenerator n a
  inv := kummerRootGenerator n a ^ (n - 1) * algebraMap R _ (↑a⁻¹ : R)
  val_inv := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.succ_le_iff.mpr hn),
      kummerRootGenerator_equation, ← map_mul]
    simp
  inv_val := by
    rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel (Nat.succ_le_iff.mpr hn),
      kummerRootGenerator_equation, ← map_mul]
    simp

theorem kummerRootUnit_pow (n : ℕ) (hn : 0 < n) (a : Rˣ) :
    kummerRootUnit n hn a ^ n = Units.map (algebraMap R (KummerRootAlgebra n a)) a := by
  apply Units.ext
  exact kummerRootGenerator_equation n a

variable {S : Type*} [CommRing S] [Algebra R S]

def kummerRootLift (n : ℕ) (a : Rˣ) (x : S) (hx : x ^ n = algebraMap R S a) :
    KummerRootAlgebra n a →ₐ[R] S :=
  AdjoinRoot.liftAlgHom (kummerRootPolynomial n a) (Algebra.ofId R S) x
    (by rw [kummerRootPolynomial_eval₂]; exact sub_eq_zero.mpr hx)

theorem kummerRootLift_generator (n : ℕ) (a : Rˣ) (x : S)
    (hx : x ^ n = algebraMap R S a) :
    kummerRootLift n a x hx (kummerRootGenerator n a) = x :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem kummerRootAlgebra_hom_ext (n : ℕ) (a : Rˣ)
    {f g : KummerRootAlgebra n a →ₐ[R] S}
    (h : f (kummerRootGenerator n a) = g (kummerRootGenerator n a)) : f = g :=
  AdjoinRoot.algHom_ext h

theorem kummerRootPolynomial_derivative_mul_X (n : ℕ) (hn : 0 < n) (a : Rˣ) :
    (kummerRootPolynomial n a).derivative * X = C (n : R) * X ^ n := by
  simp only [kummerRootPolynomial, derivative_sub, derivative_C, sub_zero, derivative_X_pow]
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.succ_le_iff.mpr hn)]

end Ladic
