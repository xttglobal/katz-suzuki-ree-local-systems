/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCoordinatePolynomialRing
public import Mathlib.RingTheory.Flat.TorsionFree

/-! The finite flat integral-closure tower k[S] -> k[R] -> B, with
S=(R^q-R)^(q-1), on the complementary normalization chart. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def coordinateRLowerMap (n : ℕ) :
    infinityBase n →ₐ[LaurentTower.Constants n] coordinateRPolynomialRing n :=
  (coordinateRPolynomialEquiv n).toAlgHom.comp
    ((aeval (coordinateRQuotientPolynomial n)).comp
      (Ladic.RationalInversion.polynomialEquiv (LaurentTower.Constants n)).symm.toAlgHom)

theorem coordinateRLowerMap_to_normalization (n : ℕ) :
    (coordinateRPolynomialToNormalization n).comp (coordinateRLowerMap n) =
      (Algebra.ofId (infinityBase n) (infinityNormalization n)).restrictScalars
        (LaurentTower.Constants n) := by
  let e := Ladic.RationalInversion.polynomialEquiv (LaurentTower.Constants n)
  have h : ((coordinateRPolynomialToNormalization n).comp (coordinateRLowerMap n)).comp
      e.toAlgHom = ((Algebra.ofId (infinityBase n) (infinityNormalization n)).restrictScalars
        (LaurentTower.Constants n)).comp e.toAlgHom := by
    apply Polynomial.algHom_ext
    change coordinateRPolynomialToNormalization n
      (coordinateRPolynomialEquiv n (aeval (coordinateRQuotientPolynomial n)
        (e.symm (e X)))) = algebraMap (infinityBase n) (infinityNormalization n) (e X)
    rw [e.symm_apply_apply, aeval_X]
    have hround (p : (LaurentTower.Constants n)[X]) :
        coordinateRPolynomialToNormalization n (coordinateRPolynomialEquiv n p) =
          coordinateRPolynomialMap n p := by
      simp [coordinateRPolynomialToNormalization]
    rw [hround]
    change coordinateRPolynomialMap n (coordinateRQuotientPolynomial n) = infinityParameter n
    exact coordinateRPolynomialMap_quotient n
  apply AlgHom.ext
  intro a
  obtain ⟨p, rfl⟩ := e.surjective a
  exact DFunLike.congr_fun h p

theorem coordinateRLowerMap_value (n : ℕ) (a : infinityBase n) :
    (coordinateRLowerMap n a : embeddedField n) =
      algebraMap (infinityBase n) (embeddedField n) a := by
  have h := DFunLike.congr_fun (coordinateRLowerMap_to_normalization n) a
  change coordinateRPolynomialToNormalization n (coordinateRLowerMap n a) =
    algebraMap (infinityBase n) (infinityNormalization n) a at h
  have hv := congrArg (fun x : infinityNormalization n => (x : embeddedField n)) h
  rw [coordinateRPolynomialToNormalization_value] at hv
  exact hv

instance coordinateRLower_algebra (n : ℕ) : Algebra (infinityBase n) (coordinateRPolynomialRing n) :=
  (coordinateRLowerMap n).toRingHom.toAlgebra
instance coordinateRLower_smul (n : ℕ) : SMul (infinityBase n) (coordinateRPolynomialRing n) :=
  (coordinateRLower_algebra n).toSMul
instance coordinateRLower_module (n : ℕ) : Module (infinityBase n) (coordinateRPolynomialRing n) :=
  Algebra.toModule

instance coordinateRNormalization_algebra (n : ℕ) :
    Algebra (coordinateRPolynomialRing n) (infinityNormalization n) :=
  (coordinateRPolynomialToNormalization n).toRingHom.toAlgebra
instance coordinateRNormalization_smul (n : ℕ) :
    SMul (coordinateRPolynomialRing n) (infinityNormalization n) :=
  (coordinateRNormalization_algebra n).toSMul
instance coordinateRNormalization_module (n : ℕ) :
    Module (coordinateRPolynomialRing n) (infinityNormalization n) := Algebra.toModule

instance coordinateRLowerNormalization_tower (n : ℕ) :
    IsScalarTower (infinityBase n) (coordinateRPolynomialRing n) (infinityNormalization n) :=
  IsScalarTower.of_algebraMap_eq (fun a =>
    (DFunLike.congr_fun (coordinateRLowerMap_to_normalization n) a).symm)

instance coordinateRNormalizationField_tower (n : ℕ) :
    IsScalarTower (coordinateRPolynomialRing n) (infinityNormalization n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq (fun x => (coordinateRPolynomialToNormalization_value n x).symm)

instance coordinateRLowerField_tower (n : ℕ) :
    IsScalarTower (infinityBase n) (coordinateRPolynomialRing n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq (fun a => (coordinateRLowerMap_value n a).symm)

instance coordinateRNormalization_torsionFree (n : ℕ) :
    Module.IsTorsionFree (coordinateRPolynomialRing n) (infinityNormalization n) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr
    (coordinateRPolynomialToNormalization_injective n)

instance coordinateRNormalization_finite (n : ℕ) :
    Module.Finite (coordinateRPolynomialRing n) (infinityNormalization n) :=
  Module.Finite.of_restrictScalars_finite (infinityBase n)
    (coordinateRPolynomialRing n) (infinityNormalization n)

instance coordinateRLower_integral (n : ℕ) :
    Algebra.IsIntegral (infinityBase n) (coordinateRPolynomialRing n) :=
  Algebra.IsIntegral.tower_bot (T := infinityNormalization n)

instance coordinateRNormalization_integralClosure (n : ℕ) :
    IsIntegralClosure (infinityNormalization n) (coordinateRPolynomialRing n) (embeddedField n) :=
  IsIntegralClosure.tower_top (R := infinityBase n)

instance coordinateRNormalization_flat (n : ℕ) :
    Module.Flat (coordinateRPolynomialRing n) (infinityNormalization n) := inferInstance

end Ree.RationalEquationField
