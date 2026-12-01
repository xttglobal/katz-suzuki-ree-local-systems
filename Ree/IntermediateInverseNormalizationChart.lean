/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateInverseNormalization
public import Ree.QuotientInverseNormalizationChart

/-! The same quotient affine chart also identifies the middle
normalization with the intermediate rational cover. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem reeQuotientInversePolynomialEquiv_intermediate_embedding (n : ℕ) :
    (algebraMap (reeQuotientInversePolynomialRing n) (Base n)).comp
      (reeQuotientInversePolynomialEquiv n).toRingHom =
        reeIntermediateInversePolynomialEmbedding n := by
  apply RingHom.ext
  intro P
  apply (algebraMap (Base n) (embeddedField n)).injective
  exact (IsScalarTower.algebraMap_apply (reeQuotientInversePolynomialRing n) (Base n)
    (embeddedField n) (reeQuotientInversePolynomialEquiv n P)).symm.trans
      (RingHom.congr_fun (reeQuotientInversePolynomialEquiv_embedding n) P)

set_option backward.isDefEq.respectTransparency false in
theorem reeIntermediateInverseAffineBaseChart_generic (n : ℕ) :
    baseGenericPoint n ≫ reeIntermediateCurve n =
      Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientInversePolynomialRing n) (Base n))) ≫
        reeQuotientInverseAffineBaseChart n := by
  rw [reeIntermediateCurve_generic, ← reeIntermediateInverseGenericMap_eq n]
  change Spec.map (CommRingCat.ofHom (reeIntermediateInversePolynomialEmbedding n)) ≫
    baseInversePolynomialChart n =
      Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientInversePolynomialRing n) (Base n))) ≫
        (Spec.map (CommRingCat.ofHom (reeQuotientInversePolynomialEquiv n).toRingHom) ≫
          baseInversePolynomialChart n)
  rw [← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun a => Spec.map (CommRingCat.ofHom a) ≫ baseInversePolynomialChart n)
    (reeQuotientInversePolynomialEquiv_intermediate_embedding n).symm

def reeIntermediateInverseAffinePreimage (n : ℕ) : Scheme :=
  pullback (reeIntermediateCurve n) (reeQuotientInverseAffineBaseChart n)

def reeIntermediateInverseAffineGenericLift (n : ℕ) :
    Spec (.of (Base n)) ⟶ reeIntermediateInverseAffinePreimage n :=
  pullback.lift (baseGenericPoint n)
    (Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientInversePolynomialRing n) (Base n))))
    (reeIntermediateInverseAffineBaseChart_generic n)

theorem reeIntermediateInverseNormalizationModel_iso_exists (n : ℕ) :
    ∃ E : reeIntermediateInverseAffinePreimage n ≅ Spec (.of (reeIntermediateInverseNormalization n)),
      E.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n))) =
          pullback.snd (reeIntermediateCurve n) (reeQuotientInverseAffineBaseChart n) ∧
      reeIntermediateInverseAffineGenericLift n ≫ E.hom =
        Spec.map (CommRingCat.ofHom (algebraMap (reeIntermediateInverseNormalization n) (Base n))) :=
  Ladic.proper_affine_normalization_iso (.of (reeQuotientInversePolynomialRing n))
    (.of (reeIntermediateInverseNormalization n)) (Base n)
    (reeIntermediateCurve n) (reeQuotientInverseAffineBaseChart n)
    (gluedBaseScheme_stalk_valuationRing n) (baseGenericIso n)
    (reeIntermediateInverseAffineBaseChart_generic n)

def reeIntermediateInverseNormalizationModelIso (n : ℕ) :
    reeIntermediateInverseAffinePreimage n ≅ Spec (.of (reeIntermediateInverseNormalization n)) :=
  (reeIntermediateInverseNormalizationModel_iso_exists n).choose

theorem reeIntermediateInverseNormalizationModelIso_over (n : ℕ) :
    (reeIntermediateInverseNormalizationModelIso n).hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n))) =
        pullback.snd (reeIntermediateCurve n) (reeQuotientInverseAffineBaseChart n) :=
  (reeIntermediateInverseNormalizationModel_iso_exists n).choose_spec.1

theorem reeIntermediateInverseNormalizationModelIso_generic (n : ℕ) :
    reeIntermediateInverseAffineGenericLift n ≫ (reeIntermediateInverseNormalizationModelIso n).hom =
      Spec.map (CommRingCat.ofHom (algebraMap (reeIntermediateInverseNormalization n) (Base n))) :=
  (reeIntermediateInverseNormalizationModel_iso_exists n).choose_spec.2

def reeIntermediateInverseNormalizationChart (n : ℕ) :
    Spec (.of (reeIntermediateInverseNormalization n)) ⟶ gluedBaseScheme n :=
  (reeIntermediateInverseNormalizationModelIso n).inv ≫
    pullback.fst (reeIntermediateCurve n) (reeQuotientInverseAffineBaseChart n)

set_option backward.isDefEq.respectTransparency false in
instance reeIntermediateInverseNormalizationChart_open (n : ℕ) : IsOpenImmersion (reeIntermediateInverseNormalizationChart n) :=
  inferInstanceAs (IsOpenImmersion ((reeIntermediateInverseNormalizationModelIso n).inv ≫
    pullback.fst (reeIntermediateCurve n) (reeQuotientInverseAffineBaseChart n)))

set_option backward.isDefEq.respectTransparency false in
theorem reeIntermediateInverseNormalizationChart_generic (n : ℕ) :
    Spec.map (CommRingCat.ofHom (algebraMap (reeIntermediateInverseNormalization n) (Base n))) ≫
      reeIntermediateInverseNormalizationChart n = baseGenericPoint n := by
  rw [← reeIntermediateInverseNormalizationModelIso_generic]
  change (_ ≫ (reeIntermediateInverseNormalizationModelIso n).hom) ≫
    ((reeIntermediateInverseNormalizationModelIso n).inv ≫ _) = _
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem reeIntermediateInverseNormalizationChart_over (n : ℕ) :
    reeIntermediateInverseNormalizationChart n ≫ reeIntermediateCurve n =
      Spec.map (CommRingCat.ofHom
        (algebraMap (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n))) ≫
          reeQuotientInverseAffineBaseChart n := by
  have h := congrArg (fun a => (reeIntermediateInverseNormalizationModelIso n).inv ≫ a)
    (reeIntermediateInverseNormalizationModelIso_over n)
  have hs : (reeIntermediateInverseNormalizationModelIso n).inv ≫
      pullback.snd (reeIntermediateCurve n) (reeQuotientInverseAffineBaseChart n) =
        Spec.map (CommRingCat.ofHom
          (algebraMap (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n))) := by
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using h.symm
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun a => (reeIntermediateInverseNormalizationModelIso n).inv ≫ a)
      (pullback.condition (f := reeIntermediateCurve n) (g := reeQuotientInverseAffineBaseChart n))).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (fun a => a ≫ reeQuotientInverseAffineBaseChart n) hs)))

end Ree.RationalEquationField
