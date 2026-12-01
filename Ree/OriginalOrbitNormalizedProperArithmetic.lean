/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalOrbitNormalizedArithmeticField
import Ree.OriginalOrbitBranchMarkedGmNormalization
import Ladic.SchemeSemilinearGenericAutomorphism

/-! The same branch-normalized proper cover is compatible with
coefficient-only q-Frobenius on its rational quotient. The quotient curve
action is independently extended from that coefficient action, and the
cover square is proved on the entire proper curve. Exact Fq affine-model
descent and arithmetic fundamental-group realization remain separate. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option autoImplicit false

def originalOrbitNormalizedProperCover {n : ℕ} (hn : 1 ≤ n) :
    gluedScheme n ⟶ gluedBaseScheme n :=
  reeQuotientCurve n ≫ (originalOrbitBranchNormalizedCurve hn).hom

theorem originalOrbitNormalizedProperCover_generic {n : ℕ} (hn : 1 ≤ n) :
    equationGenericPoint n ≫ originalOrbitNormalizedProperCover hn =
      Spec.map (CommRingCat.ofHom (originalOrbitNormalizedFieldEmbedding hn)) ≫
        baseGenericPoint n := by
  have hg : reeQuotientGenericMap n =
      Spec.map (CommRingCat.ofHom (reeQuotientFieldEmbedding n).toRingHom) ≫
        baseGenericPoint n := by
    rw [baseGenericPoint_chart, ← Category.assoc, ← Spec.map_comp]
    rfl
  change equationGenericPoint n ≫
    (reeQuotientCurve n ≫ (originalOrbitBranchNormalizedCurve hn).hom) = _
  rw [← Category.assoc, reeQuotientCurve_generic, hg, Category.assoc,
    originalOrbitBranchNormalizedCurve_generic, ← Category.assoc, ← Spec.map_comp]
  rfl

private theorem normalizedCoefficientQFrobeniusCurve_exists (n : ℕ) :
    ∃ E : gluedBaseScheme n ≅ gluedBaseScheme n,
      baseGenericPoint n ≫ E.hom =
        Spec.map (CommRingCat.ofHom
          (originalEquationCoefficientBaseAut n (originalEquationQFrobeniusConstants n)).toRingHom) ≫
            baseGenericPoint n ∧
      E.hom ≫ baseStructure n = baseStructure n ≫
        Spec.map (CommRingCat.ofHom (originalEquationQFrobeniusConstants n).toRingHom) := by
  let a := originalEquationQFrobeniusConstants n
  let b := originalEquationCoefficientBaseAut n a
  apply Ladic.proper_identifiedGenericIso_semilinear_extends (baseStructure n)
    (gluedBaseScheme_stalk_valuationRing n) (baseGenericIso n)
    (Scheme.Spec.mapIso b.toCommRingCatIso.op)
    (Scheme.Spec.mapIso a.toCommRingCatIso.op)
  change Spec.map (CommRingCat.ofHom b.toRingHom) ≫
      (baseGenericPoint n ≫ baseStructure n) =
    (baseGenericPoint n ≫ baseStructure n) ≫ Spec.map (CommRingCat.ofHom a.toRingHom)
  rw [baseGenericPoint_constants]
  change (Spec.map (CommRingCat.ofHom b.toRingHom) :
      Spec (.of (Base n)) ⟶ Spec (.of (Base n))) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (Base n))) :
        Spec (.of (Base n)) ⟶ Spec (.of (LaurentTower.Constants n))) =
    (Spec.map (CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (Base n))) :
      Spec (.of (Base n)) ⟶ Spec (.of (LaurentTower.Constants n))) ≫
      (Spec.map (CommRingCat.ofHom a.toRingHom) :
        Spec (.of (LaurentTower.Constants n)) ⟶ Spec (.of (LaurentTower.Constants n)))
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact originalEquationCoefficientBaseAut_constant n a

def originalOrbitCoefficientQFrobeniusCurve (n : ℕ) :
    gluedBaseScheme n ≅ gluedBaseScheme n :=
  (normalizedCoefficientQFrobeniusCurve_exists n).choose

theorem originalOrbitCoefficientQFrobeniusCurve_generic (n : ℕ) :
    baseGenericPoint n ≫ (originalOrbitCoefficientQFrobeniusCurve n).hom =
      Spec.map (CommRingCat.ofHom
        (originalEquationCoefficientBaseAut n (originalEquationQFrobeniusConstants n)).toRingHom) ≫
          baseGenericPoint n :=
  (normalizedCoefficientQFrobeniusCurve_exists n).choose_spec.1

theorem originalOrbitCoefficientQFrobeniusCurve_base (n : ℕ) :
    (originalOrbitCoefficientQFrobeniusCurve n).hom ≫ baseStructure n =
      baseStructure n ≫ Spec.map (CommRingCat.ofHom
        (originalEquationQFrobeniusConstants n).toRingHom) :=
  (normalizedCoefficientQFrobeniusCurve_exists n).choose_spec.2

theorem originalOrbitNormalizedProperCover_qFrobenius {n : ℕ} (hn : 1 ≤ n) :
    (originalEquationQFrobeniusCurve n).hom ≫ originalOrbitNormalizedProperCover hn =
      originalOrbitNormalizedProperCover hn ≫ (originalOrbitCoefficientQFrobeniusCurve n).hom := by
  apply Ladic.hom_eq_of_generic_eq
  apply (cancel_epi (equationGenericIso n).hom).mp
  have hE := originalEquationSemilinearCurve_generic n (originalEquationQFrobeniusConstants n)
  change equationGenericPoint n ≫
    ((originalEquationQFrobeniusCurve n).hom ≫ originalOrbitNormalizedProperCover hn) =
    equationGenericPoint n ≫
      (originalOrbitNormalizedProperCover hn ≫ (originalOrbitCoefficientQFrobeniusCurve n).hom)
  change equationGenericPoint n ≫ (originalEquationQFrobeniusCurve n).hom = _ at hE
  rw [← Category.assoc, hE, Category.assoc, originalOrbitNormalizedProperCover_generic]
  rw [← Category.assoc (equationGenericPoint n) (originalOrbitNormalizedProperCover hn)
    (originalOrbitCoefficientQFrobeniusCurve n).hom, originalOrbitNormalizedProperCover_generic]
  simp only [Category.assoc]
  rw [originalOrbitCoefficientQFrobeniusCurve_generic]
  simp only [← Category.assoc]
  congr 1
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  exact originalOrbitNormalizedFieldEmbedding_qFrobenius hn z

theorem originalOrbitBranchMarkedCover_qFrobenius_proper {n : ℕ} (hn : 1 ≤ n) :
    (reeFreeSourceOpen n).ι ≫ (originalEquationQFrobeniusCurve n).hom ≫
        originalOrbitNormalizedProperCover hn =
      (originalOrbitBranchMarkedCover hn ≫ baseStandardGmImmersion n) ≫
        (originalOrbitCoefficientQFrobeniusCurve n).hom := by
  rw [originalOrbitBranchMarkedCover_full]
  change (reeFreeSourceOpen n).ι ≫
      ((originalEquationQFrobeniusCurve n).hom ≫ originalOrbitNormalizedProperCover hn) =
    ((reeFreeSourceOpen n).ι ≫ originalOrbitNormalizedProperCover hn) ≫
      (originalOrbitCoefficientQFrobeniusCurve n).hom
  rw [originalOrbitNormalizedProperCover_qFrobenius, Category.assoc]

end Ree.RationalEquationField
