/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.ActualRationalFiniteStalkEvaluation
import Ree.OriginalReeOrbitSumTameValue
import Ree.OriginalEquationQFrobeniusTameBranch
import Ree.OriginalEquationQFrobeniusMarkedValuation
import Ladic.FunctionFieldMapStalkAt

/-! The orbit coordinate is regular at the tame branch. Its local
residue is the defined branch value, and its function-field image is
fixed by the original coefficient q-Frobenius. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace Polynomial
set_option autoImplicit false

abbrev OriginalOrbitTameStalk {n : ℕ} (hn : 1 ≤ n) :=
  (gluedBaseScheme n).presheaf.stalk (originalOrbitTameBranch hn)

def originalOrbitTameStalkChart {n : ℕ} (hn : 1 ≤ n) :
    (gluedBaseScheme n).presheaf.stalk (baseFinitePoint n (originalOrbitTameValue hn)) ≃+*
      OriginalOrbitTameStalk hn :=
  (asIso (Ladic.stalkMapAt (originalReeOrbitSumCoordinateCurve n).hom
    (originalOrbitTameBranch hn) (baseFinitePoint n (originalOrbitTameValue hn))
    (originalOrbitTameValue_spec hn))).commRingCatIsoToRingEquiv

def originalOrbitTameStalkPolynomial {n : ℕ} (hn : 1 ≤ n) :
    PolynomialBase n →+* OriginalOrbitTameStalk hn :=
  (originalOrbitTameStalkChart hn).toRingHom.comp
    (actualRationalFiniteStalkRingHom n (originalOrbitTameValue hn))

def originalOrbitTameStalkConstants {n : ℕ} (hn : 1 ≤ n) :
    LaurentTower.Constants n →+* OriginalOrbitTameStalk hn :=
  (originalOrbitTameStalkPolynomial hn).comp Polynomial.C

def originalOrbitTameStalkEvaluation {n : ℕ} (hn : 1 ≤ n) :
    OriginalOrbitTameStalk hn →+* LaurentTower.Constants n :=
  (actualRationalFiniteStalkEvaluation n (originalOrbitTameValue hn)).comp
    (originalOrbitTameStalkChart hn).symm.toRingHom

theorem originalOrbitTameStalkEvaluation_polynomial {n : ℕ} (hn : 1 ≤ n)
    (p : PolynomialBase n) :
    originalOrbitTameStalkEvaluation hn (originalOrbitTameStalkPolynomial hn p) =
      p.eval (originalOrbitTameValue hn) := by
  change actualRationalFiniteStalkEvaluation n (originalOrbitTameValue hn)
    ((originalOrbitTameStalkChart hn).symm
      (originalOrbitTameStalkChart hn
        (actualRationalFiniteStalkGerm n (originalOrbitTameValue hn) p))) = _
  rw [RingEquiv.symm_apply_apply]
  exact actualRationalFiniteStalkEvaluation_germ n (originalOrbitTameValue hn) p

theorem originalOrbitTameStalkPolynomial_field {n : ℕ} (hn : 1 ≤ n)
    (p : PolynomialBase n) :
    baseFunctionFieldEquiv n
      (algebraMap (OriginalOrbitTameStalk hn) (gluedBaseScheme n).functionField
        (originalOrbitTameStalkPolynomial hn p)) =
      originalReeOrbitSumCoordinateChange n
        (algebraMap (PolynomialBase n) (Base n) p) := by
  let E := originalReeOrbitSumCoordinateCurve n
  have hg : E.hom (genericPoint (gluedBaseScheme n)) = genericPoint (gluedBaseScheme n) :=
    genericPoint_eq_of_isOpenImmersion E.hom
  have hf := Ladic.identifiedGeneric_functionFieldMap (baseFunctionFieldEquiv n)
    E.hom hg (originalReeOrbitSumCoordinateChange n).toRingHom
    (baseRationalAutomorphism_generic n (originalReeOrbitSumCoordinateChange n))
  have hs := RingHom.congr_fun (Ladic.functionFieldMap_stalkAt E.hom hg
    (originalOrbitTameBranch hn) (baseFinitePoint n (originalOrbitTameValue hn))
    (originalOrbitTameValue_spec hn))
      (actualRationalFiniteStalkGerm n (originalOrbitTameValue hn) p)
  change Ladic.functionFieldMap E.hom hg
      (algebraMap ((gluedBaseScheme n).presheaf.stalk
        (baseFinitePoint n (originalOrbitTameValue hn))) (gluedBaseScheme n).functionField
        (actualRationalFiniteStalkGerm n (originalOrbitTameValue hn) p)) =
    algebraMap (OriginalOrbitTameStalk hn) (gluedBaseScheme n).functionField
      (originalOrbitTameStalkPolynomial hn p) at hs
  exact (congrArg (baseFunctionFieldEquiv n) hs.symm).trans
    ((RingHom.congr_fun hf _).trans
      (congrArg (originalReeOrbitSumCoordinateChange n)
        (actualRationalFiniteStalkGerm_field n (originalOrbitTameValue hn) p)))

theorem originalQuotientQFrobeniusField_orbitCoordinate (n : ℕ) :
    originalQuotientQFrobeniusField n (originalReeOrbitSumCoordinateChange n RatFunc.X) =
      originalReeOrbitSumCoordinateChange n RatFunc.X := by
  apply (reeQuotientFieldEmbedding n).injective
  change reeQuotientFieldEmbedding n
      (originalQuotientQFrobeniusField n (originalReeOrbitSumCoordinateChange n RatFunc.X)) =
    reeQuotientFieldEmbedding n (originalReeOrbitSumCoordinateChange n RatFunc.X)
  rw [originalQuotientQFrobeniusField_embedding]
  simpa only [originalReeOrbitSumFieldEmbedding_coordinateChange,
    originalReeOrbitSumFieldEmbedding_X] using
      originalFiniteEquationField_qFrobenius_fixed n _ (originalReeOrbitSum_mem_finite n)

def originalOrbitTameStalkQFrobenius {n : ℕ} (hn : 1 ≤ n) :
    OriginalOrbitTameStalk hn ≃+* OriginalOrbitTameStalk hn :=
  (asIso (Ladic.stalkMapAt (originalQuotientQFrobeniusCurve n).hom
    (originalOrbitTameBranch hn) (originalOrbitTameBranch hn)
    (originalQuotientQFrobeniusCurve_tame n (originalOrbitTameBranch hn)
      (originalOrbitTameBranch_profile hn).1 (originalOrbitTameBranch_profile hn).2))).commRingCatIsoToRingEquiv

theorem originalOrbitTameStalkQFrobenius_field {n : ℕ} (hn : 1 ≤ n)
    (r : OriginalOrbitTameStalk hn) :
    baseFunctionFieldEquiv n
      (algebraMap (OriginalOrbitTameStalk hn) (gluedBaseScheme n).functionField
        (originalOrbitTameStalkQFrobenius hn r)) =
      originalQuotientQFrobeniusField n
        (baseFunctionFieldEquiv n
          (algebraMap (OriginalOrbitTameStalk hn) (gluedBaseScheme n).functionField r)) := by
  let Q := originalQuotientQFrobeniusCurve n
  have hg : Q.hom (genericPoint (gluedBaseScheme n)) = genericPoint (gluedBaseScheme n) :=
    genericPoint_eq_of_isOpenImmersion Q.hom
  have hf := Ladic.identifiedGeneric_functionFieldMap (baseFunctionFieldEquiv n)
    Q.hom hg (originalQuotientQFrobeniusField n).toRingHom
    (originalQuotientQFrobeniusCurve_generic n)
  have hs := RingHom.congr_fun (Ladic.functionFieldMap_fixedStalk Q.hom hg
    (originalOrbitTameBranch hn)
    (originalQuotientQFrobeniusCurve_tame n (originalOrbitTameBranch hn)
      (originalOrbitTameBranch_profile hn).1 (originalOrbitTameBranch_profile hn).2)) r
  change Ladic.functionFieldMap Q.hom hg
      (algebraMap (OriginalOrbitTameStalk hn) (gluedBaseScheme n).functionField r) =
    algebraMap (OriginalOrbitTameStalk hn) (gluedBaseScheme n).functionField
      (originalOrbitTameStalkQFrobenius hn r) at hs
  exact (congrArg (baseFunctionFieldEquiv n) hs.symm).trans (RingHom.congr_fun hf _)

end Ree.RationalEquationField
