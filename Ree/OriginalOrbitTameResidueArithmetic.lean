/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalOrbitTameResidueEvaluation
import Ladic.LocalResidueSemilinearEvaluation
import Ladic.FiniteFieldRoots

/-! Arithmetic normalization from the tame local ring. The original
coefficient q-Frobenius fixes the regular orbit-coordinate germ and acts
on constant germs by the same coefficient Frobenius. Its residue is
therefore in the same embedded finite field. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace Polynomial
set_option autoImplicit false

private theorem tameStalkIdentifiedField_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (fun r : OriginalOrbitTameStalk hn =>
      baseFunctionFieldEquiv n
        (algebraMap (OriginalOrbitTameStalk hn) (gluedBaseScheme n).functionField r)) :=
  (baseFunctionFieldEquiv n).injective.comp
    (IsFractionRing.injective (OriginalOrbitTameStalk hn) (gluedBaseScheme n).functionField)

theorem originalOrbitTameStalkQFrobenius_constant {n : ℕ} (hn : 1 ≤ n)
    (c : LaurentTower.Constants n) :
    originalOrbitTameStalkQFrobenius hn (originalOrbitTameStalkConstants hn c) =
      originalOrbitTameStalkConstants hn (originalEquationQFrobeniusConstants n c) := by
  apply tameStalkIdentifiedField_injective hn
  change baseFunctionFieldEquiv n
    (algebraMap (OriginalOrbitTameStalk hn) (gluedBaseScheme n).functionField
      (originalOrbitTameStalkQFrobenius hn (originalOrbitTameStalkConstants hn c))) =
    baseFunctionFieldEquiv n
      (algebraMap (OriginalOrbitTameStalk hn) (gluedBaseScheme n).functionField
        (originalOrbitTameStalkConstants hn (originalEquationQFrobeniusConstants n c)))
  rw [originalOrbitTameStalkQFrobenius_field]
  change originalQuotientQFrobeniusField n
    (baseFunctionFieldEquiv n
      (algebraMap (OriginalOrbitTameStalk hn) (gluedBaseScheme n).functionField
        (originalOrbitTameStalkPolynomial hn (C c)))) =
    baseFunctionFieldEquiv n
      (algebraMap (OriginalOrbitTameStalk hn) (gluedBaseScheme n).functionField
        (originalOrbitTameStalkPolynomial hn (C (originalEquationQFrobeniusConstants n c))))
  simp only [originalOrbitTameStalkPolynomial_field, RatFunc.algebraMap_C,
    ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
  exact originalQuotientQFrobeniusField_constant n c

theorem originalOrbitTameStalkQFrobenius_coordinate {n : ℕ} (hn : 1 ≤ n) :
    originalOrbitTameStalkQFrobenius hn (originalOrbitTameStalkPolynomial hn X) =
      originalOrbitTameStalkPolynomial hn X := by
  apply tameStalkIdentifiedField_injective hn
  change baseFunctionFieldEquiv n
    (algebraMap (OriginalOrbitTameStalk hn) (gluedBaseScheme n).functionField
      (originalOrbitTameStalkQFrobenius hn (originalOrbitTameStalkPolynomial hn X))) =
    baseFunctionFieldEquiv n
      (algebraMap (OriginalOrbitTameStalk hn) (gluedBaseScheme n).functionField
        (originalOrbitTameStalkPolynomial hn X))
  rw [originalOrbitTameStalkQFrobenius_field]
  simp only [originalOrbitTameStalkPolynomial_field, RatFunc.algebraMap_X]
  exact originalQuotientQFrobeniusField_orbitCoordinate n

theorem originalOrbitTameResidue_qFrobenius_fixed {n : ℕ} (hn : 1 ≤ n) :
    originalEquationQFrobeniusConstants n (originalOrbitTameValue hn) =
      originalOrbitTameValue hn := by
  let j := originalOrbitTameStalkConstants hn
  let e := originalOrbitTameStalkEvaluation hn
  let s := (originalOrbitTameStalkQFrobenius hn).toRingHom
  letI : IsLocalHom s := isLocalHom_toRingHom (originalOrbitTameStalkQFrobenius hn)
  have hj (c : LaurentTower.Constants n) : e (j c) = c := by
    change originalOrbitTameStalkEvaluation hn (originalOrbitTameStalkPolynomial hn (C c)) = c
    rw [originalOrbitTameStalkEvaluation_polynomial, Polynomial.eval_C]
  have hc (c : LaurentTower.Constants n) : s (j c) = j (originalEquationQFrobeniusConstants n c) :=
    originalOrbitTameStalkQFrobenius_constant hn c
  have h := Ladic.localResidueSemilinear_fixed_germ j e hj s
    (originalEquationQFrobeniusConstants n).toRingHom hc
    (originalOrbitTameStalkPolynomial hn X) (originalOrbitTameStalkQFrobenius_coordinate hn)
  change originalEquationQFrobeniusConstants n
      (originalOrbitTameStalkEvaluation hn (originalOrbitTameStalkPolynomial hn X)) =
    originalOrbitTameStalkEvaluation hn (originalOrbitTameStalkPolynomial hn X) at h
  simpa only [originalOrbitTameStalkEvaluation_polynomial, Polynomial.eval_X] using h

theorem originalOrbitTameResidue_mem_sameFiniteField {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ReeField n, algebraMap (ReeField n) (LaurentTower.Constants n) c =
      originalOrbitTameValue hn := by
  letI : Fintype (ReeField n) := Fintype.ofFinite _
  have hcard : Fintype.card (ReeField n) = q n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 (2 * n + 1) (by omega)
  apply Ladic.finiteField_root_in_range (algebraMap (ReeField n) (LaurentTower.Constants n))
  rw [hcard]
  exact originalOrbitTameResidue_qFrobenius_fixed hn

end Ree.RationalEquationField
