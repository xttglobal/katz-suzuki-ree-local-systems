/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeQuadraticCurveIntegral
public import Ladic.PrimeASBaseChange
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public noncomputable section

/-! # An explicit finite chart at infinity of the cubic curve

Write f=quadraticLocalCubicPhase n s, m=2D, r=(m+1)/3. Since m≡2 mod 3,
the substitutions u=1/X and v=u^r Y give the integral chart
  v³-u^(2r)v-u reverse(f)(u)=0.
The chart is finite free of degree three over K[u]. An algebra
isomorphism identifies its Laurent coefficient extension with the
Artin–Schreier algebra for f(u⁻¹). The fiber at u=0 is K[v]/(v³), and the
u-linear coefficient of the constant term is the nonzero leading
coefficient of f.

This is the classical monic Artin–Schreier infinity-chart construction,
for the phase of Katz 2019, §3. The reverse-polynomial identity and
quotient base change are proved using their Mathlib APIs.
-/

namespace Ree.InfinityChart
open Polynomial Ladic CategoryTheory AlgebraicGeometry
open scoped TensorProduct LaurentPolynomial

def cubicPolynomial {A : Type*} [CommRing A] (a b : A) : A[X] :=
  X^3 - (C a * X + C b)

theorem cubicPolynomial_eval₂ {A B : Type*} [CommRing A] [CommRing B]
    (a b : A) (i : A →+* B) (x : B) :
    (cubicPolynomial a b).eval₂ i x = x^3 - (i a*x+i b) := by
  simp [cubicPolynomial]

theorem cubicPolynomial_tail_degree {A : Type*} [CommRing A] (a b : A) :
    (C a * X + C b : A[X]).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le a X).trans (natDegree_X_le)) (by simp))

theorem cubicPolynomial_monic {A : Type*} [CommRing A] [Nontrivial A] (a b : A) :
    (cubicPolynomial a b).Monic :=
  monic_X_pow_sub (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr
    (lt_of_le_of_lt (cubicPolynomial_tail_degree a b) (by decide))))

theorem cubicPolynomial_natDegree {A : Type*} [CommRing A] [Nontrivial A] (a b : A) :
    (cubicPolynomial a b).natDegree = 3 := by
  rw [cubicPolynomial, natDegree_sub_eq_left_of_natDegree_lt
    (by rw [natDegree_X_pow]; exact lt_of_le_of_lt (cubicPolynomial_tail_degree a b) (by decide)),
    natDegree_X_pow]

theorem cubicPolynomial_map {A B : Type*} [CommRing A] [CommRing B]
    (a b : A) (i : A →+* B) :
    (cubicPolynomial a b).map i = cubicPolynomial (i a) (i b) := by
  simp [cubicPolynomial]

theorem cubicRoot_equation {A : Type*} [CommRing A] (a b : A) :
    AdjoinRoot.root (cubicPolynomial a b)^3 -
      algebraMap A _ a * AdjoinRoot.root (cubicPolynomial a b) = algebraMap A _ b := by
  have hh := AdjoinRoot.eval₂_root (cubicPolynomial a b)
  rw [cubicPolynomial_eval₂] at hh
  change _ - (algebraMap A _ a * _ + algebraMap A _ b) = 0 at hh
  linear_combination hh

/-- Scalar extension of a monogenic quotient, with the tensor product. -/
def rootBaseChange {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : A[X]) : B ⊗[A] AdjoinRoot p ≃ₐ[B] AdjoinRoot (p.map (algebraMap A B)) := by
  let j : A →+* B ⊗[A] A := Algebra.TensorProduct.includeRight.toRingHom
  let e : B ⊗[A] A ≃ₐ[B] B := Algebra.TensorProduct.rid A B B
  have he : (e : B ⊗[A] A →+* B).comp j = algebraMap A B := by
    ext a
    simp [e, j, Algebra.smul_def]
  refine (AdjoinRoot.tensorAlgEquiv (R := A) p (p.map j) rfl).trans
    (AdjoinRoot.mapAlgEquiv e (p.map j) (p.map (algebraMap A B)) ?_)
  simpa only [Polynomial.map_map, he] using Associated.refl (p.map (algebraMap A B))

theorem rootBaseChange_root {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : A[X]) : rootBaseChange (B := B) p (1 ⊗ₜ[A] AdjoinRoot.root p) =
      AdjoinRoot.root (p.map (algebraMap A B)) := by
  unfold rootBaseChange
  rw [AlgEquiv.trans_apply, AdjoinRoot.tensorAlgEquiv_root]
  rw [AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]

section Scaling
variable {A : Type*} [CommRing A]

def scaledForward (f : A) (z : Aˣ) :
    AdjoinRoot (cubicPolynomial ((z : A)^2) ((z : A)^3*f)) →ₐ[A] PrimeASAlgebra 3 f :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId A _)
    (algebraMap A _ (z : A) * primeASGenerator 3 f) (by
      rw [cubicPolynomial_eval₂]
      change (algebraMap A _ (z : A) * primeASGenerator 3 f)^3 -
        (algebraMap A _ ((z : A)^2) * (algebraMap A _ (z : A) * primeASGenerator 3 f) +
          algebraMap A _ ((z : A)^3*f)) = 0
      simp only [map_mul, map_pow]
      linear_combination (algebraMap A (PrimeASAlgebra 3 f) (z : A))^3 *
        (primeASGenerator_equation 3 f))

theorem scaledBackward_root_relation (f : A) (z : Aˣ) :
    let B := AdjoinRoot (cubicPolynomial ((z : A)^2) ((z : A)^3*f))
    let v := AdjoinRoot.root (cubicPolynomial ((z : A)^2) ((z : A)^3*f))
    (algebraMap A B (↑z⁻¹ : A)*v)^3 - algebraMap A B (↑z⁻¹ : A)*v = algebraMap A B f := by
  dsimp only
  let B := AdjoinRoot (cubicPolynomial ((z : A)^2) ((z : A)^3*f))
  let v : B := AdjoinRoot.root _
  let t : B := algebraMap A B (z : A)
  let t' : B := algebraMap A B (↑z⁻¹ : A)
  have hz : t*t' = 1 := by
    change algebraMap A B (z : A)*algebraMap A B (↑z⁻¹ : A) = 1
    rw [← map_mul]; simp
  have hrel : v^3-t^2*v = t^3*algebraMap A B f := by
    have hr := cubicRoot_equation ((z : A)^2) ((z : A)^3*f)
    change v^3 - algebraMap A B ((z : A)^2)*v = algebraMap A B ((z : A)^3*f) at hr
    simpa only [map_pow, map_mul] using hr
  apply (((z.isUnit.map (algebraMap A B)).pow 3)).mul_left_cancel
  change t^3*((t'*v)^3-t'*v) = t^3*algebraMap A B f
  calc
    _ = (t*t')^3*v^3-t^2*(t*t')*v := by ring
    _ = v^3-t^2*v := by rw [hz]; ring
    _ = _ := hrel

def scaledBackward (f : A) (z : Aˣ) :
    PrimeASAlgebra 3 f →ₐ[A] AdjoinRoot (cubicPolynomial ((z : A)^2) ((z : A)^3*f)) :=
  primeASLift 3 f
    (algebraMap A _ (↑z⁻¹ : A)*AdjoinRoot.root (cubicPolynomial ((z : A)^2) ((z : A)^3*f)))
    (scaledBackward_root_relation f z)

theorem scaledForward_root (f : A) (z : Aˣ) :
    scaledForward f z (AdjoinRoot.root (cubicPolynomial ((z : A)^2) ((z : A)^3*f))) =
      algebraMap A _ (z : A)*primeASGenerator 3 f :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem scaledBackward_generator (f : A) (z : Aˣ) :
    scaledBackward f z (primeASGenerator 3 f) =
      algebraMap A _ (↑z⁻¹ : A)*AdjoinRoot.root (cubicPolynomial ((z : A)^2) ((z : A)^3*f)) :=
  primeASLift_generator 3 f _ _

def scaledEquiv (f : A) (z : Aˣ) :
    AdjoinRoot (cubicPolynomial ((z : A)^2) ((z : A)^3*f)) ≃ₐ[A] PrimeASAlgebra 3 f :=
  AlgEquiv.ofAlgHom (scaledForward f z) (scaledBackward f z)
    (by
      apply primeASAlgebra_hom_ext
      change scaledForward f z (scaledBackward f z (primeASGenerator 3 f)) = _
      rw [scaledBackward_generator, map_mul, AlgHom.commutes, scaledForward_root,
        ← mul_assoc, ← map_mul]
      simp)
    (by
      apply AdjoinRoot.algHom_ext
      change scaledBackward f z (scaledForward f z (AdjoinRoot.root _)) = _
      rw [scaledForward_root, map_mul, AlgHom.commutes, scaledBackward_generator,
        ← mul_assoc, ← map_mul]
      simp)

end Scaling

variable {K : Type} [Field K] [CharP K 3]

def scaleExponent (n : ℕ) : ℕ := (2*D n+1)/3

theorem scaleExponent_identity (n : ℕ) : 3*scaleExponent n = 2*D n+1 := by
  have := D_mod_three n
  unfold scaleExponent
  omega

theorem scaleExponent_pos (n : ℕ) : 0 < scaleExponent n := by
  have := scaleExponent_identity n
  omega

def equation (n : ℕ) (s : K) : K[X][X] :=
  cubicPolynomial (X^(2*scaleExponent n)) (X*(quadraticLocalCubicPhase n s).reverse)

theorem equation_monic (n : ℕ) (s : K) : (equation n s).Monic :=
  cubicPolynomial_monic _ _

theorem equation_natDegree (n : ℕ) (s : K) : (equation n s).natDegree = 3 :=
  cubicPolynomial_natDegree _ _

abbrev CoordinateAlgebra (n : ℕ) (s : K) := AdjoinRoot (equation n s)

instance coordinateAlgebra_free (n : ℕ) (s : K) : Module.Free K[X] (CoordinateAlgebra n s) :=
  (equation_monic n s).free_adjoinRoot

instance coordinateAlgebra_finite (n : ℕ) (s : K) : Module.Finite K[X] (CoordinateAlgebra n s) :=
  (equation_monic n s).finite_adjoinRoot

theorem coordinateAlgebra_finrank (n : ℕ) (s : K) :
    Module.finrank K[X] (CoordinateAlgebra n s) = 3 := by
  rw [(AdjoinRoot.powerBasis' (equation_monic n s)).finrank]
  exact equation_natDegree n s

abbrev chart (n : ℕ) (s : K) : Scheme := Spec (.of (CoordinateAlgebra n s))

def projection (n : ℕ) (s : K) : chart n s ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] (CoordinateAlgebra n s)))

theorem projection_finite (n : ℕ) (s : K) : IsFinite (projection n s) := by
  change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K[X] (CoordinateAlgebra n s))))
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

def laurentCoordinate : K[X] →+* K[T;T⁻¹] :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T 1)

def oppositePhase (n : ℕ) (s : K) : K[T;T⁻¹] :=
  (quadraticLocalCubicPhase n s).eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1))

def oppositeCoordinate : K[X] →+* K[T;T⁻¹] :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))

def scaleUnit (n : ℕ) : (K[T;T⁻¹])ˣ where
  val := LaurentPolynomial.T (scaleExponent n)
  inv := LaurentPolynomial.T (-(scaleExponent n : ℤ))
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

theorem reversedPhase_scaling (n : ℕ) (s : K) (hs : s ≠ 0) :
    (scaleUnit (K := K) n : K[T;T⁻¹])^3 * oppositePhase n s =
      laurentCoordinate (X*(quadraticLocalCubicPhase n s).reverse) := by
  have hrev := Polynomial.eval₂_reverse_mul_pow LaurentPolynomial.C
    (LaurentPolynomial.T (-1) : K[T;T⁻¹]) (quadraticLocalCubicPhase n s)
  simp only [LaurentPolynomial.invOf_T, neg_neg,
    quadraticLocalCubicPhase_natDegree n s hs] at hrev
  change (LaurentPolynomial.T (scaleExponent n) : K[T;T⁻¹])^3 *
    (quadraticLocalCubicPhase n s).eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1)) = _
  rw [← hrev]
  have ht : (LaurentPolynomial.T (scaleExponent n) : K[T;T⁻¹])^3 *
      LaurentPolynomial.T (-1)^(2*D n) = LaurentPolynomial.T 1 := by
    rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    congr 1
    have := scaleExponent_identity n
    omega
  calc
    _ = ((LaurentPolynomial.T (scaleExponent n) : K[T;T⁻¹])^3 *
          LaurentPolynomial.T (-1)^(2*D n)) *
        (quadraticLocalCubicPhase n s).reverse.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 1) := by ring
    _ = _ := by
      rw [ht]
      simp only [laurentCoordinate, coe_eval₂RingHom, eval₂_mul, eval₂_X]

theorem equation_laurent (n : ℕ) (s : K) (hs : s ≠ 0) :
    (equation n s).map laurentCoordinate =
      cubicPolynomial ((scaleUnit (K := K) n : K[T;T⁻¹])^2)
        ((scaleUnit (K := K) n : K[T;T⁻¹])^3 * oppositePhase n s) := by
  rw [equation, cubicPolynomial_map, reversedPhase_scaling n s hs]
  congr 1
  simp only [laurentCoordinate, coe_eval₂RingHom, eval₂_pow, eval₂_X, scaleUnit,
    LaurentPolynomial.T_pow]
  congr 1
  push_cast
  ring

/-- An explicit isomorphism on the common invertible-coordinate chart. -/
def overlapEquiv (n : ℕ) (s : K) (hs : s ≠ 0) :
    AdjoinRoot ((equation n s).map laurentCoordinate) ≃ₐ[K[T;T⁻¹]]
      PrimeASAlgebra 3 (oppositePhase n s) :=
  (AdjoinRoot.algEquivOfEq _ _ _ (equation_laurent n s hs)).trans
    (scaledEquiv (oppositePhase n s) (scaleUnit n))

/-- The overlap comparison includes the tensor extension of the infinity
chart along K[u] → K[u,u⁻¹]. -/
def tensorOverlapEquiv (n : ℕ) (s : K) (hs : s ≠ 0) :
    letI := (laurentCoordinate (K := K)).toAlgebra
    letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
    K[T;T⁻¹] ⊗[K[X]] CoordinateAlgebra n s ≃ₐ[K[T;T⁻¹]]
      PrimeASAlgebra 3 (oppositePhase n s) := by
  letI := (laurentCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  exact (rootBaseChange (B := K[T;T⁻¹]) (equation n s)).trans (overlapEquiv n s hs)

/-- The original affine curve has the same overlap algebra under X=u⁻¹.
Together with tensorOverlapEquiv this compares the tensor extensions of
both charts, not merely their field-valued solutions. -/
def affineTensorOverlapEquiv (n : ℕ) (s : K) :
    letI := (oppositeCoordinate (K := K)).toAlgebra
    letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
    K[T;T⁻¹] ⊗[K[X]] QuadraticLocalCurveAlgebra n s ≃ₐ[K[T;T⁻¹]]
      PrimeASAlgebra 3 (oppositePhase n s) := by
  letI := (oppositeCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  exact primeASBaseChangeEquiv 3 (B := K[T;T⁻¹]) (quadraticLocalCubicPhase n s)

/-- The infinity generator has precisely the required scaling on the overlap. -/
theorem tensorOverlapEquiv_root (n : ℕ) (s : K) (hs : s ≠ 0) :
    letI := (laurentCoordinate (K := K)).toAlgebra
    letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
    tensorOverlapEquiv n s hs (1 ⊗ₜ[K[X]] AdjoinRoot.root (equation n s)) =
      algebraMap K[T;T⁻¹] _ (LaurentPolynomial.T (scaleExponent n)) *
        primeASGenerator 3 (oppositePhase n s) := by
  letI := (laurentCoordinate (K := K)).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  have hr : rootBaseChange (B := K[T;T⁻¹]) (equation n s)
      (1 ⊗ₜ[K[X]] AdjoinRoot.root (equation n s)) =
        AdjoinRoot.root ((equation n s).map laurentCoordinate) := rootBaseChange_root _
  rw [tensorOverlapEquiv, AlgEquiv.trans_apply, hr,
    overlapEquiv, AlgEquiv.trans_apply, AdjoinRoot.algEquivOfEq_root]
  exact scaledForward_root (oppositePhase n s) (scaleUnit n)

theorem equation_at_zero (n : ℕ) (s : K) :
    (equation n s).map (Polynomial.evalRingHom (0 : K)) = (X^3 : K[X]) := by
  rw [equation, cubicPolynomial_map]
  have hpos : 0 < 2*scaleExponent n := Nat.mul_pos (by decide) (scaleExponent_pos n)
  simp [cubicPolynomial, zero_pow hpos.ne']

/-- The scheme-theoretic fiber of the finite infinity chart is the
length-three algebra K[v]/(v³), not three separate points. -/
def infinityFiberEquiv (n : ℕ) (s : K) :
    letI := (Polynomial.evalRingHom (0 : K)).toAlgebra
    K ⊗[K[X]] CoordinateAlgebra n s ≃ₐ[K] AdjoinRoot (X^3 : K[X]) := by
  letI := (Polynomial.evalRingHom (0 : K)).toAlgebra
  exact (rootBaseChange (B := K) (equation n s)).trans
    (AdjoinRoot.algEquivOfEq K _ _ (equation_at_zero n s))

/-- The u-linear coefficient at infinity is nonzero. This is the explicit
transversality certificate for a later smoothness proof. -/
theorem infinity_linear_coefficient (n : ℕ) (s : K) (hs : s ≠ 0) :
    (X*(quadraticLocalCubicPhase n s).reverse).derivative.eval 0 =
        (quadraticLocalCubicPhase n s).leadingCoeff ∧
      (quadraticLocalCubicPhase n s).leadingCoeff ≠ 0 := by
  refine ⟨?_, leadingCoeff_ne_zero.mpr ?_⟩
  · rw [derivative_mul, derivative_X, one_mul, eval_add, eval_mul,
      eval_X, zero_mul, add_zero, ← coeff_zero_eq_eval_zero, coeff_zero_reverse]
  · intro hz
    have hd := quadraticLocalCubicPhase_natDegree n s hs
    rw [hz, natDegree_zero] at hd
    have := D_sub_one n
    omega

end Ree.InfinityChart
