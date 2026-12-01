/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalEquationSemilinearCurveAction
import Ree.RationalCurveStalks
import Ree.RationalBaseGenericPoint

/-! The canonical coefficient q-Frobenius descends to the same full-Ree
quotient curve. The quotient automorphism is extended from the invariant
field; the square with the original cover is proved at the generic point
and then on the entire proper curve. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option autoImplicit false

def originalQuotientQFrobeniusField (n : ℕ) : Base n ≃+* Base n :=
  ((reeInvariantRationalEquiv n).toRingEquiv.trans (originalInvariantQFrobenius n)).trans
    (reeInvariantRationalEquiv n).symm.toRingEquiv

theorem originalQuotientQFrobeniusField_embedding (n : ℕ) (z : Base n) :
    reeQuotientFieldEmbedding n (originalQuotientQFrobeniusField n z) =
      originalEquationQFrobenius n (reeQuotientFieldEmbedding n z) := by
  change ((reeInvariantRationalEquiv n)
      ((reeInvariantRationalEquiv n).symm
        (originalInvariantQFrobenius n ((reeInvariantRationalEquiv n) z))) : embeddedField n) = _
  rw [AlgEquiv.apply_symm_apply]
  exact originalInvariantQFrobenius_coe n ((reeInvariantRationalEquiv n) z)

theorem originalQuotientQFrobeniusField_constant (n : ℕ) (c : LaurentTower.Constants n) :
    originalQuotientQFrobeniusField n (algebraMap (LaurentTower.Constants n) (Base n) c) =
      algebraMap (LaurentTower.Constants n) (Base n)
        (originalEquationQFrobeniusConstants n c) := by
  apply (reeQuotientFieldEmbedding n).injective
  change reeQuotientFieldEmbedding n
      (originalQuotientQFrobeniusField n (algebraMap (LaurentTower.Constants n) (Base n) c)) =
    reeQuotientFieldEmbedding n (algebraMap (LaurentTower.Constants n) (Base n)
      (originalEquationQFrobeniusConstants n c))
  rw [originalQuotientQFrobeniusField_embedding, AlgHom.commutes, AlgHom.commutes]
  exact originalEquationConstantSemilinear_constant n (originalEquationQFrobeniusConstants n) c

private theorem quotientQFrobeniusCurve_exists (n : ℕ) :
    ∃ E : gluedBaseScheme n ≅ gluedBaseScheme n,
      baseGenericPoint n ≫ E.hom =
        Spec.map (CommRingCat.ofHom (originalQuotientQFrobeniusField n).toRingHom) ≫
          baseGenericPoint n ∧
      E.hom ≫ baseStructure n = baseStructure n ≫
        Spec.map (CommRingCat.ofHom (originalEquationQFrobeniusConstants n).toRingHom) := by
  apply Ladic.proper_identifiedGenericIso_semilinear_extends (baseStructure n)
    (gluedBaseScheme_stalk_valuationRing n) (baseGenericIso n)
    (Scheme.Spec.mapIso (originalQuotientQFrobeniusField n).toCommRingCatIso.op)
    (Scheme.Spec.mapIso (originalEquationQFrobeniusConstants n).toCommRingCatIso.op)
  change Spec.map (CommRingCat.ofHom (originalQuotientQFrobeniusField n).toRingHom) ≫
      (baseGenericPoint n ≫ baseStructure n) =
    (baseGenericPoint n ≫ baseStructure n) ≫
      Spec.map (CommRingCat.ofHom (originalEquationQFrobeniusConstants n).toRingHom)
  rw [baseGenericPoint_constants]
  change (Spec.map (CommRingCat.ofHom (originalQuotientQFrobeniusField n).toRingHom) :
      Spec (.of (Base n)) ⟶ Spec (.of (Base n))) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (Base n))) :
        Spec (.of (Base n)) ⟶ Spec (.of (LaurentTower.Constants n))) =
    (Spec.map (CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (Base n))) :
      Spec (.of (Base n)) ⟶ Spec (.of (LaurentTower.Constants n))) ≫
      (Spec.map (CommRingCat.ofHom (originalEquationQFrobeniusConstants n).toRingHom) :
        Spec (.of (LaurentTower.Constants n)) ⟶ Spec (.of (LaurentTower.Constants n)))
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact originalQuotientQFrobeniusField_constant n

def originalQuotientQFrobeniusCurve (n : ℕ) : gluedBaseScheme n ≅ gluedBaseScheme n :=
  (quotientQFrobeniusCurve_exists n).choose

theorem originalQuotientQFrobeniusCurve_generic (n : ℕ) :
    baseGenericPoint n ≫ (originalQuotientQFrobeniusCurve n).hom =
      Spec.map (CommRingCat.ofHom (originalQuotientQFrobeniusField n).toRingHom) ≫
        baseGenericPoint n := (quotientQFrobeniusCurve_exists n).choose_spec.1

theorem originalQuotientQFrobeniusCurve_base (n : ℕ) :
    (originalQuotientQFrobeniusCurve n).hom ≫ baseStructure n = baseStructure n ≫
      Spec.map (CommRingCat.ofHom (originalEquationQFrobeniusConstants n).toRingHom) :=
  (quotientQFrobeniusCurve_exists n).choose_spec.2

private theorem quotientGenericMap_field (n : ℕ) :
    reeQuotientGenericMap n =
      Spec.map (CommRingCat.ofHom (reeQuotientFieldEmbedding n).toRingHom) ≫
        baseGenericPoint n := by
  rw [baseGenericPoint_chart, ← Category.assoc, ← Spec.map_comp]
  rfl

theorem originalQuotientQFrobeniusCurve_cover (n : ℕ) :
    (originalEquationQFrobeniusCurve n).hom ≫ reeQuotientCurve n =
      reeQuotientCurve n ≫ (originalQuotientQFrobeniusCurve n).hom := by
  apply Ladic.hom_eq_of_generic_eq
  apply (cancel_epi (equationGenericIso n).hom).mp
  have hE : equationGenericPoint n ≫ (originalEquationQFrobeniusCurve n).hom =
      Spec.map (CommRingCat.ofHom (originalEquationQFrobenius n).toRingHom) ≫
        equationGenericPoint n :=
    originalEquationSemilinearCurve_generic n (originalEquationQFrobeniusConstants n)
  change equationGenericPoint n ≫ ((originalEquationQFrobeniusCurve n).hom ≫ _) =
    equationGenericPoint n ≫ (_ ≫ (originalQuotientQFrobeniusCurve n).hom)
  rw [← Category.assoc, hE, Category.assoc, reeQuotientCurve_generic]
  rw [← Category.assoc (equationGenericPoint n) (reeQuotientCurve n)
    (originalQuotientQFrobeniusCurve n).hom, reeQuotientCurve_generic]
  simp only [quotientGenericMap_field, Category.assoc]
  rw [originalQuotientQFrobeniusCurve_generic]
  simp only [← Category.assoc]
  congr 1
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  exact (originalQuotientQFrobeniusField_embedding n z).symm

theorem originalQuotientQFrobeniusCurve_wild (n : ℕ) :
    (originalQuotientQFrobeniusCurve n).hom (reeQuotientCurve n (markedPoint n)) =
      reeQuotientCurve n (markedPoint n) := by
  have h := congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f (markedPoint n))
    (originalQuotientQFrobeniusCurve_cover n)
  change reeQuotientCurve n ((originalEquationQFrobeniusCurve n).hom (markedPoint n)) = _ at h
  rw [originalEquationQFrobeniusCurve_markedPoint] at h
  exact h.symm

end Ree.RationalEquationField
