/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymRationalPoints
import Ladic.QuadraticKummerAlgebra

/-! The degree of the Prym map follows from its quadratic presentation
over the target cubic curve, for every parameter. -/
noncomputable section
namespace Ree.DefiningField
open Ladic Polynomial CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [CharP K 3] (f : K[X])
private abbrev AS (f : K[X]) := PrimeASAlgebra 3 f
private abbrev Xf (f : K[X]) := algebraMap K[X] (AS f) X
private abbrev Yf (f : K[X]) := primeASGenerator 3 f
private abbrev F := f.comp (X^2)
private abbrev Q := QuadraticKummerAlgebra (Xf f)
private abbrev root := quadraticKummerGenerator (Xf f)
private abbrev inc := Algebra.algHom K (AS f) (Q f)

private theorem as_ext {B : Type} [CommRing B] [Algebra K B] {h g : AS f →ₐ[K] B}
    (hx : h (Xf f) = g (Xf f)) (hy : h (Yf f) = g (Yf f)) : h = g :=
  AdjoinRoot.algHom_ext' (Polynomial.algHom_ext hx) hy

private theorem aeval_abscissa (p : K[X]) : aeval (Xf f) p = algebraMap K[X] (AS f) p := by
  have e : aeval (Xf f) = AdjoinRoot.ofAlgHom K (primeASPolynomial 3 f) :=
    Polynomial.algHom_ext (by rw [aeval_X]; rfl)
  exact AlgHom.congr_fun e p

@[simp] private theorem square_X : prymSquareHom f (Xf f) = Xf (F f)^2 := by
  simp [prymSquareHom, Xf, AdjoinRoot.algebraMap_eq]

@[simp] private theorem square_Y : prymSquareHom f (Yf f) = Yf (F f) := by
  simp [prymSquareHom, Yf, primeASGenerator]

private def forward : Q f →ₐ[K] AS (F f) :=
  AdjoinRoot.liftAlgHom _ (prymSquareHom f) (Xf (F f)) (by
    rw [quadraticKummerPolynomial_eval₂]
    exact sub_eq_zero.mpr (square_X f).symm)

private def backward : AS (F f) →ₐ[K] Q f :=
  AdjoinRoot.liftAlgHom _ (aeval (root f)) (inc f (Yf f)) (by
    rw [primeASPolynomial_eval₂, ← map_pow, ← map_sub, primeASGenerator_equation, sub_eq_zero]
    change _ = aeval (root f) (f.comp (X^2))
    rw [aeval_comp, map_pow, aeval_X, quadraticKummerGenerator_equation]
    change _ = aeval (inc f (Xf f)) f
    rw [aeval_algHom_apply, aeval_abscissa])

@[simp] private theorem forward_base (b : AS f) : forward f (inc f b) = prymSquareHom f b := by
  exact AdjoinRoot.liftAlgHom_of .. 
@[simp] private theorem forward_root : forward f (root f) = Xf (F f) := by
  exact AdjoinRoot.liftAlgHom_root ..
@[simp] private theorem backward_X : backward f (Xf (F f)) = root f := by
  simp [backward, Xf, AdjoinRoot.algebraMap_eq]
@[simp] private theorem backward_Y : backward f (Yf (F f)) = inc f (Yf f) := by
  exact AdjoinRoot.liftAlgHom_root ..

private theorem backward_square : (backward f).comp (prymSquareHom f) = inc f := by
  apply as_ext f
  · simp [quadraticKummerGenerator_equation, inc]
  · simp

def prymQuadraticPresentation :
    letI := (prymSquareHom f).toRingHom.toAlgebra
    Q f ≃ₐ[AS f] AS (F f) := by
  letI := (prymSquareHom f).toRingHom.toAlgebra
  have right : (forward f).comp (backward f) = AlgHom.id K _ := by
    apply as_ext (F f)
    · simp
    · change forward f (backward f (Yf (F f))) = Yf (F f)
      rw [backward_Y, forward_base, square_Y]
  have left : (backward f).comp (forward f) = AlgHom.id K _ := by
    apply AdjoinRoot.algHom_ext'
    · apply AlgHom.ext
      intro b
      change backward f (forward f (inc f b)) = inc f b
      rw [forward_base]
      exact AlgHom.congr_fun (backward_square f) b
    · change backward f (forward f (root f)) = root f
      rw [forward_root, backward_X]
  exact AlgEquiv.ofRingEquiv (f := (AlgEquiv.ofAlgHom (forward f) (backward f) right left).toRingEquiv)
    (fun b => forward_base f b)

theorem prymSquare_finite_free :
    letI := (prymSquareHom f).toRingHom.toAlgebra
    Module.Free (AS f) (AS (F f)) ∧ Module.Finite (AS f) (AS (F f)) ∧ Module.finrank (AS f) (AS (F f)) = 2 := by
  letI := (prymSquareHom f).toRingHom.toAlgebra
  let e := (prymQuadraticPresentation f).toLinearEquiv
  exact ⟨Module.Free.of_equiv e, Module.Finite.of_surjective e.toLinearMap e.surjective,
    e.finrank_eq.symm.trans (quadraticKummerAlgebra_finrank _)⟩

end Ree.DefiningField
