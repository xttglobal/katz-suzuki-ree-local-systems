/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeCurveGluing
public import Ree.ReeQuadraticCurveAction
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.CategoryTheory.Endomorphism

@[expose] public noncomputable section

/-! # Deck transformations on the infinity chart and compactified curve

The infinity coordinates are u=1/X, v=u^rY, with r=(2D+1)/3 odd.
Thus the cubic and quadratic actions are respectively
  (u,v) ↦ (u,v+c u^r),   (u,v) ↦ (-u,-v).
These are classical Artin–Schreier and quadratic-cover symmetries of the
published phase.
-/

namespace Ree.InfinityChart
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]

def infinityU (n : ℕ) (s : K) : CoordinateAlgebra n s := algebraMap K[X] _ X
def infinityV (n : ℕ) (s : K) : CoordinateAlgebra n s := AdjoinRoot.root (equation n s)

instance coordinateAlgebra_nontrivial (n : ℕ) (s : K) : Nontrivial (CoordinateAlgebra n s) := by
  refine ⟨⟨AdjoinRoot.mk (equation n s) 1, 0, ?_⟩⟩
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (equation_monic n s) one_ne_zero
    (by rw [natDegree_one, equation_natDegree]; decide)

instance coordinateAlgebra_charP (n : ℕ) (s : K) : CharP (CoordinateAlgebra n s) 3 :=
  charP_of_injective_algebraMap (algebraMap K (CoordinateAlgebra n s)).injective 3

theorem infinity_hom_ext (n : ℕ) (s : K)
    {B : Type*} [CommRing B] [Algebra K B]
    {f g : CoordinateAlgebra n s →ₐ[K] B}
    (hu : f (infinityU n s) = g (infinityU n s))
    (hv : f (infinityV n s) = g (infinityV n s)) : f = g := by
  apply AdjoinRoot.algHom_ext'
  · apply Polynomial.algHom_ext
    exact hu
  · exact hv

theorem infinity_equation (n : ℕ) (s : K) :
    infinityV n s ^ 3 - infinityU n s ^ (2*scaleExponent n) * infinityV n s =
      algebraMap K[X] _ (X*(quadraticLocalCubicPhase n s).reverse) := by
  have hh := AdjoinRoot.eval₂_root (equation n s)
  change (X^3 - (C (X^(2*scaleExponent n))*X +
      C (X*(quadraticLocalCubicPhase n s).reverse))).eval₂
        (algebraMap K[X] (CoordinateAlgebra n s)) (infinityV n s) = 0 at hh
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_add, eval₂_mul, eval₂_C, map_pow] at hh
  change infinityV n s ^ 3 -
    (infinityU n s ^ (2*scaleExponent n) * infinityV n s + _) = 0 at hh
  linear_combination hh

theorem scaleExponent_odd (n : ℕ) : Odd (scaleExponent n) := by
  have he := scaleExponent_identity n
  rw [Nat.odd_iff]
  omega

theorem coeff_comp_negX (p : K[X]) (i : ℕ) :
    (p.comp (-X)).coeff i = p.coeff i * (-1)^i := by
  rw [show (-X : K[X]) = C (-1)*X by simp]
  exact comp_C_mul_X_coeff

theorem reversedPhase_even (n : ℕ) (s : K) (hs : s ≠ 0) :
    (quadraticLocalCubicPhase n s).reverse.comp (-X) =
      (quadraticLocalCubicPhase n s).reverse := by
  ext i
  rw [coeff_comp_negX]
  by_cases hi : i ≤ 2*D n
  · simp only [coeff_reverse, quadraticLocalCubicPhase_natDegree n s hs, revAt_le hi]
    have he := congrArg (fun p : K[X] => p.coeff (2*D n-i))
      (quadraticLocalCubicPhase_even n s)
    rw [coeff_comp_negX] at he
    have hp : (-1 : K)^i = (-1 : K)^(2*D n-i) := by
      rw [neg_one_pow_eq_pow_mod_two i, neg_one_pow_eq_pow_mod_two (2*D n-i)]
      congr 1
      omega
    rw [hp]
    exact he
  · have hz : (quadraticLocalCubicPhase n s).reverse.coeff i = 0 :=
      coeff_eq_zero_of_natDegree_lt ((reverse_natDegree_le _).trans_lt
        (by rw [quadraticLocalCubicPhase_natDegree n s hs]; omega))
    rw [hz, zero_mul]

def infinityCubicHom (n : ℕ) (s : K) (c : ZMod 3) :
    CoordinateAlgebra n s →ₐ[K] CoordinateAlgebra n s :=
  AdjoinRoot.liftAlgHom (equation n s) (IsScalarTower.toAlgHom K K[X] _)
    (infinityV n s + algebraMap K _ (primeASConstant 3 c) * infinityU n s ^ scaleExponent n) (by
      change (X^3 - (C (X^(2*scaleExponent n))*X + C (X*(quadraticLocalCubicPhase n s).reverse))).eval₂
        (algebraMap K[X] (CoordinateAlgebra n s)) _ = 0
      simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_add, eval₂_mul, eval₂_C, map_pow]
      change (_ + _ * infinityU n s ^ scaleExponent n)^3 -
        (infinityU n s ^ (2*scaleExponent n) * (_ + _ * infinityU n s ^ scaleExponent n) + _) = 0
      rw [add_pow_char, mul_pow, ← map_pow, primeASConstant_pow]
      rw [show infinityU n s ^ (2*scaleExponent n) =
        (infinityU n s ^ scaleExponent n)^2 by rw [← pow_mul]; congr 1; omega]
      linear_combination infinity_equation n s)

@[simp] theorem infinityCubicHom_U (n : ℕ) (s : K) (c : ZMod 3) :
    infinityCubicHom n s c (infinityU n s) = infinityU n s :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ X

@[simp] theorem infinityCubicHom_V (n : ℕ) (s : K) (c : ZMod 3) :
    infinityCubicHom n s c (infinityV n s) = infinityV n s +
      algebraMap K _ (primeASConstant 3 c) * infinityU n s ^ scaleExponent n :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem infinityCubicHom_add (n : ℕ) (s : K) (c d : ZMod 3) :
    (infinityCubicHom n s c).comp (infinityCubicHom n s d) = infinityCubicHom n s (c+d) := by
  apply infinity_hom_ext n s
  · simp
  · simp only [AlgHom.comp_apply, infinityCubicHom_V, map_add, map_mul, map_pow,
      AlgHom.commutes, infinityCubicHom_U]
    ring

theorem infinityCubicHom_zero (n : ℕ) (s : K) :
    infinityCubicHom n s 0 = AlgHom.id K _ := by
  apply infinity_hom_ext n s <;> simp

def infinityCubicEquiv (n : ℕ) (s : K) (c : ZMod 3) :
    CoordinateAlgebra n s ≃ₐ[K] CoordinateAlgebra n s :=
  AlgEquiv.ofAlgHom (infinityCubicHom n s c) (infinityCubicHom n s (-c))
    (by rw [infinityCubicHom_add, add_neg_cancel, infinityCubicHom_zero])
    (by rw [infinityCubicHom_add, neg_add_cancel, infinityCubicHom_zero])

@[simp] theorem infinityCubicEquiv_U (n : ℕ) (s : K) (c : ZMod 3) :
    infinityCubicEquiv n s c (infinityU n s) = infinityU n s := infinityCubicHom_U n s c

@[simp] theorem infinityCubicEquiv_V (n : ℕ) (s : K) (c : ZMod 3) :
    infinityCubicEquiv n s c (infinityV n s) = infinityV n s +
      algebraMap K _ (primeASConstant 3 c) * infinityU n s ^ scaleExponent n :=
  infinityCubicHom_V n s c

def infinityReflectionBase (n : ℕ) (s : K) : K[X] →ₐ[K] CoordinateAlgebra n s :=
  (IsScalarTower.toAlgHom K K[X] _).comp Polynomial.algEquivAevalNegX.toAlgHom

theorem infinityReflectionBase_apply (n : ℕ) (s : K) (p : K[X]) :
    infinityReflectionBase n s p = algebraMap K[X] _ (p.comp (-X)) := rfl

def infinityReflectionHom (n : ℕ) (s : K) (hs : s ≠ 0) :
    CoordinateAlgebra n s →ₐ[K] CoordinateAlgebra n s :=
  AdjoinRoot.liftAlgHom (equation n s) (infinityReflectionBase n s) (-infinityV n s) (by
    change (X^3 - (C (X^(2*scaleExponent n))*X + C (X*(quadraticLocalCubicPhase n s).reverse))).eval₂
      (infinityReflectionBase n s).toRingHom (-infinityV n s) = 0
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_add, eval₂_mul, eval₂_C]
    change (-infinityV n s)^3 -
      (infinityReflectionBase n s (X^(2*scaleExponent n)) * -infinityV n s +
        infinityReflectionBase n s (X*(quadraticLocalCubicPhase n s).reverse)) = 0
    simp only [infinityReflectionBase_apply, pow_comp, X_comp, mul_comp,
      reversedPhase_even n s hs]
    rw [show (-X : K[X])^(2*scaleExponent n) = X^(2*scaleExponent n) from
      (show Even (2*scaleExponent n) from ⟨scaleExponent n, by omega⟩).neg_pow X]
    simp only [neg_mul, map_neg, map_pow]
    change (-infinityV n s)^3 -
      (infinityU n s^(2*scaleExponent n) * -infinityV n s +
        -(algebraMap K[X] (CoordinateAlgebra n s)) (X*(quadraticLocalCubicPhase n s).reverse)) = 0
    linear_combination -(infinity_equation n s))

@[simp] theorem infinityReflectionHom_U (n : ℕ) (s : K) (hs : s ≠ 0) :
    infinityReflectionHom n s hs (infinityU n s) = -infinityU n s := by
  change infinityReflectionHom n s hs (AdjoinRoot.of (equation n s) X) = -infinityU n s
  rw [infinityReflectionHom, AdjoinRoot.liftAlgHom_of, infinityReflectionBase_apply, X_comp]
  exact map_neg _ _

@[simp] theorem infinityReflectionHom_V (n : ℕ) (s : K) (hs : s ≠ 0) :
    infinityReflectionHom n s hs (infinityV n s) = -infinityV n s :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem infinityReflectionHom_square (n : ℕ) (s : K) (hs : s ≠ 0) :
    (infinityReflectionHom n s hs).comp (infinityReflectionHom n s hs) = AlgHom.id K _ := by
  apply infinity_hom_ext n s <;> simp

def infinityReflection (n : ℕ) (s : K) (hs : s ≠ 0) :
    CoordinateAlgebra n s ≃ₐ[K] CoordinateAlgebra n s :=
  AlgEquiv.ofAlgHom (infinityReflectionHom n s hs) (infinityReflectionHom n s hs)
    (infinityReflectionHom_square n s hs) (infinityReflectionHom_square n s hs)

@[simp] theorem infinityReflection_U (n : ℕ) (s : K) (hs : s ≠ 0) :
    infinityReflection n s hs (infinityU n s) = -infinityU n s := infinityReflectionHom_U n s hs

@[simp] theorem infinityReflection_V (n : ℕ) (s : K) (hs : s ≠ 0) :
    infinityReflection n s hs (infinityV n s) = -infinityV n s := infinityReflectionHom_V n s hs

theorem infinityReflection_square (n : ℕ) (s : K) (hs : s ≠ 0) :
    infinityReflection n s hs * infinityReflection n s hs = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact infinityReflectionHom_square n s hs

theorem infinityCubic_reflection_commute (n : ℕ) (s : K) (hs : s ≠ 0) (c : ZMod 3) :
    Commute (infinityCubicEquiv n s c) (infinityReflection n s hs) := by
  change _ * _ = _ * _
  apply AlgEquiv.coe_toAlgHom_injective
  apply infinity_hom_ext n s
  · simp
  · simp [Odd.neg_pow (scaleExponent_odd n), add_comm]

/-- Over every commutative K-algebra the quadratic fixed points in the
infinity chart are exactly u=v=0. In particular the nonreduced u=0 fiber
is not incorrectly treated as fixed scheme-theoretically. -/
theorem infinityReflection_fixed_iff (n : ℕ) (s : K) (hs : s ≠ 0)
    {B : Type*} [CommRing B] [Algebra K B] (f : CoordinateAlgebra n s →ₐ[K] B) :
    f.comp (infinityReflection n s hs).toAlgHom = f ↔
      f (infinityU n s) = 0 ∧ f (infinityV n s) = 0 := by
  have hthree : (3 : B) = 0 := by
    calc
      (3 : B) = algebraMap K B (3 : K) := (map_ofNat (algebraMap K B) 3).symm
      _ = 0 := by rw [show (3 : K) = 0 from CharP.cast_eq_zero K 3, map_zero]
  have hz (z : B) (h : -z = z) : z = 0 := by
    calc
      z = (3 : B)*z + (-z-z) := by ring
      _ = 0 := by rw [hthree, zero_mul, h, sub_self, add_zero]
  constructor
  · intro he
    constructor
    · apply hz
      simpa using congrArg (fun g : CoordinateAlgebra n s →ₐ[K] B => g (infinityU n s)) he
    · apply hz
      simpa using congrArg (fun g : CoordinateAlgebra n s →ₐ[K] B => g (infinityV n s)) he
  · rintro ⟨hu, hv⟩
    apply infinity_hom_ext n s <;> simp [hu, hv]

end Ree.InfinityChart
