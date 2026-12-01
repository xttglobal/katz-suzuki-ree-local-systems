/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCoordinateLine
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.DedekindDomain.Basic

/-! The subring k[R] of the full equation field, equipped with its
polynomial equivalence and its concrete map into the infinity
normalization. Its fraction field is the k(R). -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def coordinateRPolynomialRing (n : ℕ) : Subalgebra (LaurentTower.Constants n) (embeddedField n) :=
  Algebra.adjoin (LaurentTower.Constants n) {(coordinates n).R}

def coordinateRPolynomialEquiv (n : ℕ) :
    (LaurentTower.Constants n)[X] ≃ₐ[LaurentTower.Constants n] coordinateRPolynomialRing n :=
  Polynomial.algEquivOfTranscendental (LaurentTower.Constants n) (coordinates n).R
    (coordinateR_transcendental n)

def coordinateRPolynomialToNormalization (n : ℕ) :
    coordinateRPolynomialRing n →ₐ[LaurentTower.Constants n] infinityNormalization n :=
  (coordinateRPolynomialMap n).comp (coordinateRPolynomialEquiv n).symm.toAlgHom

theorem coordinateRPolynomialEquiv_value (n : ℕ) (p : (LaurentTower.Constants n)[X]) :
    (coordinateRPolynomialEquiv n p : embeddedField n) = aeval (coordinates n).R p := by
  change (aeval (⟨(coordinates n).R, Algebra.self_mem_adjoin_singleton
    (LaurentTower.Constants n) (coordinates n).R⟩ : coordinateRPolynomialRing n) p :
      embeddedField n) = aeval (coordinates n).R p
  exact Polynomial.coe_aeval_mk_apply (coordinates n).R
    (Algebra.self_mem_adjoin_singleton (LaurentTower.Constants n) (coordinates n).R)

theorem coordinateRPolynomialToNormalization_value (n : ℕ) (x : coordinateRPolynomialRing n) :
    (coordinateRPolynomialToNormalization n x : embeddedField n) = (x : embeddedField n) := by
  obtain ⟨p, rfl⟩ := (coordinateRPolynomialEquiv n).surjective x
  have he : coordinateRPolynomialToNormalization n (coordinateRPolynomialEquiv n p) =
      coordinateRPolynomialMap n p := by
    simp [coordinateRPolynomialToNormalization]
  rw [he, coordinateRPolynomialEquiv_value]
  let e : infinityNormalization n →ₐ[LaurentTower.Constants n] embeddedField n :=
    (infinityNormalization n).val.restrictScalars (LaurentTower.Constants n)
  change e (aeval (infinityR n) p) = aeval (coordinates n).R p
  have hR : e (infinityR n) = (coordinates n).R := rfl
  rw [← aeval_algHom_apply, hR]

theorem coordinateRPolynomialToNormalization_injective (n : ℕ) :
    Function.Injective (coordinateRPolynomialToNormalization n) := by
  intro x y h
  apply Subtype.ext
  simpa only [coordinateRPolynomialToNormalization_value] using
    congrArg (fun z : infinityNormalization n => (z : embeddedField n)) h

instance coordinateRPolynomialRing_principal (n : ℕ) :
    IsPrincipalIdealRing (coordinateRPolynomialRing n) :=
  IsPrincipalIdealRing.of_surjective (coordinateRPolynomialEquiv n).toRingHom
    (coordinateRPolynomialEquiv n).surjective

instance coordinateRPolynomialField_algebra (n : ℕ) :
    Algebra (coordinateRPolynomialRing n) (coordinateRField n) :=
  (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin
    (LaurentTower.Constants n) {(coordinates n).R})).toAlgebra
instance coordinateRPolynomialField_smul (n : ℕ) :
    SMul (coordinateRPolynomialRing n) (coordinateRField n) :=
  (coordinateRPolynomialField_algebra n).toSMul
instance coordinateRPolynomialField_module (n : ℕ) :
    Module (coordinateRPolynomialRing n) (coordinateRField n) := Algebra.toModule

instance coordinateRPolynomialField_faithful (n : ℕ) :
    FaithfulSMul (coordinateRPolynomialRing n) (coordinateRField n) :=
  Subalgebra.inclusion.faithfulSMul (IntermediateField.algebra_adjoin_le_adjoin
    (LaurentTower.Constants n) {(coordinates n).R})

instance coordinateRPolynomialRing_fractionRing (n : ℕ) :
    IsFractionRing (coordinateRPolynomialRing n) (coordinateRField n) := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x, hx, y, hy, h⟩ := IntermediateField.mem_adjoin_iff_div.mp z.property
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, Subtype.ext h⟩

end Ree.RationalEquationField
