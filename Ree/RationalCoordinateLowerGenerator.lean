/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCoordinateLowerFieldTower
public import Ladic.PolynomialCoordinateRelation

/-! The R ring generator and its monic irreducible quotient-coordinate
relation. The relation is identified with the ring minimal polynomial. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance coordinateGeneratorLower_algebra (n : ℕ) :
    Algebra (infinityBase n) (coordinateRPolynomialRing n) := coordinateRLower_algebra n
local instance coordinateGeneratorLower_smul (n : ℕ) :
    SMul (infinityBase n) (coordinateRPolynomialRing n) := coordinateRLower_smul n
local instance coordinateGeneratorLower_module (n : ℕ) :
    Module (infinityBase n) (coordinateRPolynomialRing n) := coordinateRLower_module n

instance coordinateLowerConstants_tower (n : ℕ) :
    IsScalarTower (LaurentTower.Constants n) (infinityBase n) (coordinateRPolynomialRing n) :=
  IsScalarTower.of_algebraMap_eq (fun a => ((coordinateRLowerMap n).commutes a).symm)

local instance coordinateLowerGeneratorBase_algebra (n : ℕ) : Algebra (Base n) (embeddedField n) :=
  (embeddedField n).toSubalgebra.algebra
local instance coordinateLowerGeneratorBase_smul (n : ℕ) : SMul (Base n) (embeddedField n) :=
  (coordinateLowerGeneratorBase_algebra n).toSMul
local instance coordinateLowerGeneratorBase_module (n : ℕ) : Module (Base n) (embeddedField n) :=
  Algebra.toModule

theorem coordinateRLowerMap_injective (n : ℕ) : Function.Injective (coordinateRLowerMap n) := by
  intro x y he
  apply FaithfulSMul.algebraMap_injective (infinityBase n) (embeddedField n)
  simpa only [coordinateRLowerMap_value] using
    congrArg (fun z : coordinateRPolynomialRing n => (z : embeddedField n)) he

instance coordinateLowerPolynomial_torsionFree (n : ℕ) :
    Module.IsTorsionFree (infinityBase n) (coordinateRPolynomialRing n) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr (coordinateRLowerMap_injective n)

def coordinateRGenerator (n : ℕ) : coordinateRPolynomialRing n := coordinateRPolynomialEquiv n X

theorem coordinateRGenerator_value (n : ℕ) :
    (coordinateRGenerator n : embeddedField n) = (coordinates n).R := by
  rw [coordinateRGenerator, coordinateRPolynomialEquiv_value, aeval_X]

theorem coordinateRGenerator_normalization (n : ℕ) :
    coordinateRPolynomialToNormalization n (coordinateRGenerator n) = infinityR n := by
  apply Subtype.val_injective
  exact (coordinateRPolynomialToNormalization_value n _).trans (coordinateRGenerator_value n)

private theorem polynomial_equiv_adjoin (k A B : Type*) [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (e : k[X] ≃ₐ[k] B) : Algebra.adjoin A ({e X} : Set B) = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨p, rfl⟩ := e.surjective x
  let J := Algebra.adjoin A ({e X} : Set B)
  have hX : e X ∈ J := Algebra.subset_adjoin (Set.mem_singleton _)
  have hC (a : k) : e (C a) ∈ J := by
    change e (algebraMap k k[X] a) ∈ J
    rw [e.commutes, IsScalarTower.algebraMap_apply k A B]
    exact J.algebraMap_mem _
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using J.add_mem hp hq
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact J.mul_mem (hC a) (J.pow_mem hX m)

theorem coordinateRGenerator_adjoin (n : ℕ) :
    Algebra.adjoin (infinityBase n) ({coordinateRGenerator n} : Set (coordinateRPolynomialRing n)) = ⊤ :=
  polynomial_equiv_adjoin (LaurentTower.Constants n) (infinityBase n)
    (coordinateRPolynomialRing n) (coordinateRPolynomialEquiv n)

theorem coordinateRQuotientPolynomial_monic (n : ℕ) : (coordinateRQuotientPolynomial n).Monic :=
  (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast q_gt_one n)).pow _

theorem coordinateRQuotientPolynomial_natDegree (n : ℕ) :
    (coordinateRQuotientPolynomial n).natDegree = q n * (q n - 1) := by
  have hlang : ((X : (LaurentTower.Constants n)[X]) ^ q n - X).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast q_gt_one n)
  have hdeg : (X : (LaurentTower.Constants n)[X]).natDegree <
      ((X : (LaurentTower.Constants n)[X]) ^ q n).natDegree := by
    simpa only [natDegree_X, natDegree_X_pow] using q_gt_one n
  rw [coordinateRQuotientPolynomial, hlang.natDegree_pow,
    natDegree_sub_eq_left_of_natDegree_lt hdeg, natDegree_X_pow, Nat.mul_comm]

def coordinateRLowerRelation (n : ℕ) : (infinityBase n)[X] :=
  (coordinateRQuotientPolynomial n).map (algebraMap (LaurentTower.Constants n) (infinityBase n)) -
    C (infinityCoordinate n)

private theorem coordinateRLowerRelation_map (n : ℕ) :
    coordinateRLowerRelation n =
      (Ladic.polynomialCoordinateRelation (coordinateRQuotientPolynomial n)).map
        (Ladic.RationalInversion.polynomialEquiv (LaurentTower.Constants n)).toRingHom := by
  let e := Ladic.RationalInversion.polynomialEquiv (LaurentTower.Constants n)
  have hc : e.toRingHom.comp C = algebraMap (LaurentTower.Constants n) (infinityBase n) := by
    apply RingHom.ext
    intro a
    exact e.commutes a
  change (coordinateRQuotientPolynomial n).map
    (algebraMap (LaurentTower.Constants n) (infinityBase n)) - C (infinityCoordinate n) =
    ((coordinateRQuotientPolynomial n).map C - C X).map e.toRingHom
  rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_C, hc]
  rfl

theorem coordinateRLowerRelation_irreducible (n : ℕ) : Irreducible (coordinateRLowerRelation n) := by
  rw [coordinateRLowerRelation_map]
  exact (MulEquiv.irreducible_iff
    (Polynomial.mapEquiv (Ladic.RationalInversion.polynomialEquiv
      (LaurentTower.Constants n)).toRingEquiv).toMulEquiv).mpr
    (Ladic.polynomialCoordinateRelation_irreducible _)

theorem coordinateRLowerRelation_monic (n : ℕ) : (coordinateRLowerRelation n).Monic := by
  rw [coordinateRLowerRelation_map]
  apply Monic.map
  apply Ladic.polynomialCoordinateRelation_monic (coordinateRQuotientPolynomial_monic n)
  apply natDegree_pos_iff_degree_pos.mp
  rw [coordinateRQuotientPolynomial_natDegree]
  exact Nat.mul_pos (Nat.zero_lt_of_lt (q_gt_one n)) (Nat.sub_pos_of_lt (q_gt_one n))

theorem coordinateRLowerRelation_aeval (n : ℕ) :
    aeval (coordinateRGenerator n) (coordinateRLowerRelation n) = 0 := by
  have he : (coordinateRPolynomialEquiv n).toAlgHom = aeval (coordinateRGenerator n) := by
    apply Polynomial.algHom_ext
    rw [aeval_X]
    rfl
  rw [coordinateRLowerRelation, aeval_sub, aeval_map_algebraMap, aeval_C]
  change aeval (coordinateRGenerator n) (coordinateRQuotientPolynomial n) -
    coordinateRLowerMap n (infinityCoordinate n) = 0
  rw [← he]
  simp [coordinateRLowerMap, infinityCoordinate]

private theorem relation_minpoly (A B : Type*) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Algebra A B]
    [Module.IsTorsionFree A B] (x : B) (p : A[X]) (hm : p.Monic)
    (hir : Irreducible p) (hr : aeval x p = 0) : p = minpoly A x := by
  have hi : IsIntegral A x := ⟨p, hm, hr⟩
  exact eq_of_monic_of_associated hm (minpoly.monic hi)
    ((minpoly.irreducible hi).associated_of_dvd hir
      (minpoly.isIntegrallyClosed_dvd hi hr)).symm

theorem coordinateRLowerRelation_minpoly (n : ℕ) :
    coordinateRLowerRelation n = minpoly (infinityBase n) (coordinateRGenerator n) :=
  relation_minpoly (infinityBase n) (coordinateRPolynomialRing n)
    (coordinateRGenerator n) (coordinateRLowerRelation n)
    (coordinateRLowerRelation_monic n) (coordinateRLowerRelation_irreducible n)
    (coordinateRLowerRelation_aeval n)

end Ree.RationalEquationField
