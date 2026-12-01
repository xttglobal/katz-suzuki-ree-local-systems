/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FourierPhaseSheaf
public import Ree.OpenTensorInput

@[expose] public section

/-! # Specialization of the Fourier parameter on A^1_t × G_m,x
The coefficient variable t is evaluated; the invertible x coordinate is fixed.
-/
namespace Ree
open Polynomial CategoryTheory AlgebraicGeometry Ladic
variable {K : Type} [CommRing K]

noncomputable def laurentFourierParameterMap (t : K) :
    LaurentPolynomial K[X] →+* LaurentPolynomial K :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp (Polynomial.evalRingHom t))
    (multiplicativeCoordinate K)

theorem laurentFourierParameter_coordinate (t : K) :
    Units.map (laurentFourierParameterMap t).toMonoidHom (multiplicativeCoordinate K[X]) =
      multiplicativeCoordinate K := by
  apply Units.ext
  change laurentFourierParameterMap t (LaurentPolynomial.T 1) = LaurentPolynomial.T 1
  simp [laurentFourierParameterMap, multiplicativeCoordinate]

theorem laurentFourierParameter_toLaurent (t : K) (p : K[X][X]) :
    laurentFourierParameterMap t (Polynomial.toLaurent p) =
      Polynomial.toLaurent (p.map (Polynomial.evalRingHom t)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, Polynomial.map_add] using congrArg₂ (· + ·) hp hq
  | monomial n a =>
      simp [laurentFourierParameterMap, multiplicativeCoordinate]

theorem laurentFourierPhase_specialize (n : ℕ) (t : K) :
    laurentFourierParameterMap t (Polynomial.toLaurent (fourierPhase (K := K) n)) =
      Polynomial.toLaurent (katzPoly n + C t * X) := by
  rw [laurentFourierParameter_toLaurent, fourierPhase_specialize]

noncomputable def laurentFourierParameterMorphism (t : K) :
    Spec (.of (LaurentPolynomial K)) ⟶ Spec (.of (LaurentPolynomial K[X])) :=
  Spec.map (CommRingCat.ofHom (laurentFourierParameterMap t))

theorem laurentFourierParameter_square (t : K) :
    laurentFourierParameterMorphism t ≫ multiplicativeLineInclusion K[X] =
      multiplicativeLineInclusion K ≫ fourierParameterMorphism t := by
  rw [laurentFourierParameterMorphism, multiplicativeLineInclusion, multiplicativeLineInclusion,
    fourierParameterMorphism, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun f : CommRingCat.of K[X][X] ⟶ CommRingCat.of (LaurentPolynomial K) => Spec.map f)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact laurentFourierParameter_toLaurent t
end Ree
