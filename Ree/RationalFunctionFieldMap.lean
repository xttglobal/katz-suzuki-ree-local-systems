/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalFunctionField
public import Ladic.SchemeGenericStalkMap

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry TopologicalSpace

theorem gluedCover_genericPoint (n : ℕ) :
    gluedCoverMap n (genericPoint (gluedScheme n)) = genericPoint (gluedBaseScheme n) :=
  Ladic.genericPoint_eq_of_surjective (gluedCoverMap n) (gluedCoverMap_surjective n).surj

/-- The map of generic stalks induced by the constructed scheme cover. -/
def gluedCoverFunctionFieldMap (n : ℕ) :
    (gluedBaseScheme n).functionField →+* (gluedScheme n).functionField :=
  Ladic.functionFieldMap (gluedCoverMap n) (gluedCover_genericPoint n)

theorem gluedCoverFunctionFieldMap_germ (n : ℕ) (r : PolynomialBase n) :
    gluedCoverFunctionFieldMap n
      (Ladic.affineChartToFunctionField (R := .of (PolynomialBase n))
        (X := gluedBaseScheme n) (affineBaseToGlued n)
        (hi := affineBaseToGlued_open n) r) =
      Ladic.affineChartToFunctionField (R := .of (affineNormalization n))
        (X := gluedScheme n) (affineToGlued n) (hi := affineToGlued_open n)
        (algebraMap (PolynomialBase n) (affineNormalization n) r) := by
  apply Ladic.functionFieldMap_chart_germ
    (CommRingCat.ofHom (algebraMap (PolynomialBase n) (affineNormalization n)))
    (affineToGlued n) (affineBaseToGlued n)
    (hi := affineToGlued_open n) (hj := affineBaseToGlued_open n)
    (gluedCoverMap n) (affineToGlued_cover n) (gluedCover_genericPoint n)
  exact Ladic.genericPoint_eq_of_surjective
    (X := Spec (.of (affineNormalization n))) (Y := Spec (.of (PolynomialBase n)))
    (affineCoverMap n) (affineCoverMap_flat_surjective n).2.surj

/-- In the specified function fields, the geometric cover induces exactly
the previously constructed rational-base inclusion. -/
theorem gluedCoverFunctionFieldMap_comparison (n : ℕ) :
    ((equationFunctionFieldEquiv n).toRingHom.comp (gluedCoverFunctionFieldMap n)).comp
        (baseFunctionFieldEquiv n).symm.toRingHom =
      algebraMap (Base n) (embeddedField n) := by
  apply IsFractionRing.ringHom_ext (A := PolynomialBase n)
  intro r
  have he : (baseFunctionFieldEquiv n).symm
      (algebraMap (PolynomialBase n) (Base n) r) =
      Ladic.affineChartToFunctionField (R := .of (PolynomialBase n))
        (X := gluedBaseScheme n) (affineBaseToGlued n)
        (hi := affineBaseToGlued_open n) r := by
    apply (baseFunctionFieldEquiv n).injective
    rw [RingEquiv.apply_symm_apply, baseFunctionFieldEquiv_germ]
  change equationFunctionFieldEquiv n (gluedCoverFunctionFieldMap n
      ((baseFunctionFieldEquiv n).symm (algebraMap (PolynomialBase n) (Base n) r))) =
    algebraMap (Base n) (embeddedField n) (algebraMap (PolynomialBase n) (Base n) r)
  refine (congrArg (fun x => equationFunctionFieldEquiv n
    (gluedCoverFunctionFieldMap n x)) he).trans ?_
  refine (congrArg (equationFunctionFieldEquiv n)
    (gluedCoverFunctionFieldMap_germ n r)).trans ?_
  exact (equationFunctionFieldEquiv_germ n _).trans
    ((IsScalarTower.algebraMap_apply (PolynomialBase n) (affineNormalization n)
      (embeddedField n) r).symm.trans
      (IsScalarTower.algebraMap_apply (PolynomialBase n) (Base n) (embeddedField n) r))

theorem gluedCoverFunctionFieldMap_apply (n : ℕ) (x : (gluedBaseScheme n).functionField) :
    equationFunctionFieldEquiv n (gluedCoverFunctionFieldMap n x) =
      algebraMap (Base n) (embeddedField n) (baseFunctionFieldEquiv n x) := by
  have he := RingHom.congr_fun (gluedCoverFunctionFieldMap_comparison n)
    (baseFunctionFieldEquiv n x)
  simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply] using he

instance gluedCoverFunctionFieldAlgebra (n : ℕ) :
    Algebra (gluedBaseScheme n).functionField (gluedScheme n).functionField :=
  (gluedCoverFunctionFieldMap n).toAlgebra

theorem gluedCoverFunctionField_inverse_comparison (n : ℕ) :
    (algebraMap (gluedBaseScheme n).functionField (gluedScheme n).functionField).comp
        (baseFunctionFieldEquiv n).symm.toRingHom =
      (equationFunctionFieldEquiv n).symm.toRingHom.comp
        (algebraMap (Base n) (embeddedField n)) := by
  ext x
  apply (equationFunctionFieldEquiv n).injective
  change equationFunctionFieldEquiv n
      (gluedCoverFunctionFieldMap n ((baseFunctionFieldEquiv n).symm x)) =
    equationFunctionFieldEquiv n
      ((equationFunctionFieldEquiv n).symm (algebraMap (Base n) (embeddedField n) x))
  rw [gluedCoverFunctionFieldMap_apply, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply]

instance gluedCoverFunctionField_finite (n : ℕ) :
    FiniteDimensional (gluedBaseScheme n).functionField (gluedScheme n).functionField :=
  Module.Finite.of_equiv_equiv (baseFunctionFieldEquiv n).symm
    (equationFunctionFieldEquiv n).symm (gluedCoverFunctionField_inverse_comparison n)

instance gluedCoverFunctionField_galois (n : ℕ) :
    IsGalois (gluedBaseScheme n).functionField (gluedScheme n).functionField :=
  IsGalois.of_equiv_equiv (f := (baseFunctionFieldEquiv n).symm)
    (g := (equationFunctionFieldEquiv n).symm) (gluedCoverFunctionField_inverse_comparison n)

theorem gluedCoverFunctionField_degree (n : ℕ) :
    Module.finrank (gluedBaseScheme n).functionField (gluedScheme n).functionField =
      q n ^ 3 * (q n - 1) := by
  refine (Algebra.finrank_eq_of_equiv_equiv (baseFunctionFieldEquiv n)
    (equationFunctionFieldEquiv n) ?_).trans (full_degree n)
  apply RingHom.ext
  intro x
  exact (gluedCoverFunctionFieldMap_apply n x).symm

end Ree.RationalEquationField
