/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCoordinateQInertia
public import Ladic.DedekindDifferentSupport
public import Mathlib.RingTheory.Jacobson.Ring

/-! The affine R-coordinate normalization layer is unramified at every closed
prime, and its trace-dual different is the unit ideal. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance 10] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

private theorem fraction_faithful (A B : Type*) [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra A B] [Module.IsTorsionFree A B] :
    FaithfulSMul A (FractionRing B) := by
  letI : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr
    (Module.isTorsionFree_iff_algebraMap_injective.mp inferInstance)
  exact FractionRing.instFaithfulSMul A B

local instance coordinateQDifferentFraction_algebra (n : ℕ) :
    Algebra (coordinateRPolynomialRing n) (FractionRing (infinityNormalization n)) :=
  OreLocalization.instAlgebra
local instance coordinateQDifferentFraction_smul (n : ℕ) :
    SMul (coordinateRPolynomialRing n) (FractionRing (infinityNormalization n)) := Algebra.toSMul
local instance coordinateQDifferentFraction_faithful (n : ℕ) :
    FaithfulSMul (coordinateRPolynomialRing n) (FractionRing (infinityNormalization n)) :=
  fraction_faithful (coordinateRPolynomialRing n) (infinityNormalization n)
local instance coordinateQDifferentFractionField_algebra (n : ℕ) :
    Algebra (FractionRing (coordinateRPolynomialRing n)) (FractionRing (infinityNormalization n)) :=
  FractionRing.liftAlgebra (coordinateRPolynomialRing n) (FractionRing (infinityNormalization n))

private theorem perfect_residue_of_finiteType (k A : Type*) [Field k] [PerfectField k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (p : Ideal A) [p.IsMaximal] : PerfectField p.ResidueField := by
  haveI : Algebra.FiniteType k p.ResidueField :=
    Algebra.FiniteType.of_surjective ((Algebra.ofId A p.ResidueField).restrictScalars k)
      p.algebraMap_residueField_surjective
  haveI : Module.Finite k p.ResidueField := finite_of_finite_type_of_isJacobsonRing k _
  exact Algebra.IsAlgebraic.perfectField k

instance coordinateRPolynomial_finiteType (n : ℕ) :
    Algebra.FiniteType (LaurentTower.Constants n) (coordinateRPolynomialRing n) :=
  Algebra.FiniteType.equiv inferInstance (coordinateRPolynomialEquiv n)

instance coordinateRPolynomial_residuePerfect (n : ℕ)
    (p : Ideal (coordinateRPolynomialRing n)) [p.IsMaximal] : PerfectField p.ResidueField :=
  perfect_residue_of_finiteType (LaurentTower.Constants n) (coordinateRPolynomialRing n) p

instance coordinateRNormalization_fractionSeparable (n : ℕ) :
    Algebra.IsSeparable (FractionRing (coordinateRPolynomialRing n))
      (FractionRing (infinityNormalization n)) := by
  letI : Algebra.IsSeparable (coordinateRField n) (embeddedField n) :=
    (IsGaloisGroup.isGalois (coordinateQSubgroup n) (coordinateRField n)
      (embeddedField n)).to_isSeparable
  exact Ladic.fractionRing_separable_of_models (A := coordinateRPolynomialRing n)
    (B := infinityNormalization n) (coordinateRField n) (embeddedField n)

theorem coordinateQNormalization_ramification_index_one (n : ℕ)
    (p : Ideal (coordinateRPolynomialRing n)) [p.IsMaximal]
    (P : Ideal (infinityNormalization n)) [P.IsPrime] [P.LiesOver p] :
    P.ramificationIdx (coordinateRPolynomialRing n) = 1 := by
  have h := (Ideal.card_inertia_eq_ramificationIdxIn (G := coordinateQSubgroup n) p P).trans
    (Ideal.ramificationIdxIn_eq_ramificationIdx p P (coordinateQSubgroup n))
  rw [coordinateQNormalization_prime_inertia] at h
  exact h.symm.trans (by simp)

theorem coordinateQNormalization_unramified_at (n : ℕ)
    (p : Ideal (coordinateRPolynomialRing n)) [p.IsMaximal]
    (P : Ideal (infinityNormalization n)) [P.IsPrime] [P.LiesOver p] :
    Algebra.IsUnramifiedAt (coordinateRPolynomialRing n) P :=
  (Ladic.closedPrime_unramified_iff_index_one p P).mpr
    (coordinateQNormalization_ramification_index_one n p P)

theorem coordinateQNormalization_different_top (n : ℕ) :
    differentIdeal (coordinateRPolynomialRing n) (infinityNormalization n) = ⊤ := by
  by_contra h
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ h
  letI : P.IsMaximal := hP
  let p := P.under (coordinateRPolynomialRing n)
  letI : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  have hn := (Ladic.closedPrime_not_dvd_different_iff_index_one p P).mpr
    (coordinateQNormalization_ramification_index_one n p P)
  exact hn (Ideal.dvd_iff_le.mpr hle)

end Ree.RationalEquationField
