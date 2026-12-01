/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateQuotientNormalization
public import Ree.QuotientNormalizationChart

/-! The same quotient affine chart also identifies the middle
normalization with the intermediate rational cover. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

theorem reeQuotientPolynomialEquiv_intermediate_embedding (n : ℕ) :
    (algebraMap (reeQuotientPolynomialRing n) (Base n)).comp
      (reeQuotientPolynomialEquiv n).toRingHom =
        (reeIntermediateFieldEmbedding n).toRingHom.comp
          (algebraMap (PolynomialBase n) (Base n)) := by
  apply RingHom.ext
  intro P
  apply (algebraMap (Base n) (embeddedField n)).injective
  exact (IsScalarTower.algebraMap_apply (reeQuotientPolynomialRing n) (Base n)
    (embeddedField n) (reeQuotientPolynomialEquiv n P)).symm.trans
      (RingHom.congr_fun (reeQuotientPolynomialEquiv_embedding n) P)

set_option backward.isDefEq.respectTransparency false in
theorem reeIntermediateAffineBaseChart_generic (n : ℕ) :
    baseGenericPoint n ≫ reeIntermediateCurve n =
      Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientPolynomialRing n) (Base n))) ≫
        reeQuotientAffineBaseChart n := by
  let ψ := (reeIntermediateFieldEmbedding n).toRingHom.comp
    (algebraMap (PolynomialBase n) (Base n))
  have h0 : reeIntermediateGenericMap n = Spec.map (CommRingCat.ofHom ψ) ≫ affineBaseToGlued n := by
    change Spec.map (CommRingCat.ofHom (reeIntermediateFieldEmbedding n).toRingHom) ≫
      baseGenericPoint n = _
    rw [baseGenericPoint_chart]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (fun a => a ≫ affineBaseToGlued n)
        (Spec.map_comp (CommRingCat.ofHom (algebraMap (PolynomialBase n) (Base n)))
          (CommRingCat.ofHom (reeIntermediateFieldEmbedding n).toRingHom)).symm)
  have h1 : Spec.map (CommRingCat.ofHom ψ) ≫ affineBaseToGlued n =
      Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientPolynomialRing n) (Base n))) ≫
        reeQuotientAffineBaseChart n := by
    exact (congrArg (fun a => Spec.map (CommRingCat.ofHom a) ≫ affineBaseToGlued n)
      (reeQuotientPolynomialEquiv_intermediate_embedding n).symm).trans
        ((congrArg (fun a => a ≫ affineBaseToGlued n)
          (Spec.map_comp (CommRingCat.ofHom (reeQuotientPolynomialEquiv n).toRingHom)
            (CommRingCat.ofHom (algebraMap (reeQuotientPolynomialRing n) (Base n))))).trans
              (Category.assoc _ _ _))
  exact (reeIntermediateCurve_generic n).trans (h0.trans h1)

def reeIntermediateAffinePreimage (n : ℕ) : Scheme :=
  pullback (reeIntermediateCurve n) (reeQuotientAffineBaseChart n)

def reeIntermediateAffineGenericLift (n : ℕ) :
    Spec (.of (Base n)) ⟶ reeIntermediateAffinePreimage n :=
  pullback.lift (baseGenericPoint n)
    (Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientPolynomialRing n) (Base n))))
    (reeIntermediateAffineBaseChart_generic n)

theorem reeIntermediateNormalizationModel_iso_exists (n : ℕ) :
    ∃ E : reeIntermediateAffinePreimage n ≅ Spec (.of (reeIntermediateNormalization n)),
      E.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap (reeQuotientPolynomialRing n) (reeIntermediateNormalization n))) =
          pullback.snd (reeIntermediateCurve n) (reeQuotientAffineBaseChart n) ∧
      reeIntermediateAffineGenericLift n ≫ E.hom =
        Spec.map (CommRingCat.ofHom (algebraMap (reeIntermediateNormalization n) (Base n))) :=
  Ladic.proper_affine_normalization_iso (.of (reeQuotientPolynomialRing n))
    (.of (reeIntermediateNormalization n)) (Base n)
    (reeIntermediateCurve n) (reeQuotientAffineBaseChart n)
    (gluedBaseScheme_stalk_valuationRing n) (baseGenericIso n)
    (reeIntermediateAffineBaseChart_generic n)

def reeIntermediateNormalizationModelIso (n : ℕ) :
    reeIntermediateAffinePreimage n ≅ Spec (.of (reeIntermediateNormalization n)) :=
  (reeIntermediateNormalizationModel_iso_exists n).choose

theorem reeIntermediateNormalizationModelIso_over (n : ℕ) :
    (reeIntermediateNormalizationModelIso n).hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (reeQuotientPolynomialRing n) (reeIntermediateNormalization n))) =
        pullback.snd (reeIntermediateCurve n) (reeQuotientAffineBaseChart n) :=
  (reeIntermediateNormalizationModel_iso_exists n).choose_spec.1

theorem reeIntermediateNormalizationModelIso_generic (n : ℕ) :
    reeIntermediateAffineGenericLift n ≫ (reeIntermediateNormalizationModelIso n).hom =
      Spec.map (CommRingCat.ofHom (algebraMap (reeIntermediateNormalization n) (Base n))) :=
  (reeIntermediateNormalizationModel_iso_exists n).choose_spec.2

def reeIntermediateNormalizationChart (n : ℕ) :
    Spec (.of (reeIntermediateNormalization n)) ⟶ gluedBaseScheme n :=
  (reeIntermediateNormalizationModelIso n).inv ≫
    pullback.fst (reeIntermediateCurve n) (reeQuotientAffineBaseChart n)

set_option backward.isDefEq.respectTransparency false in
instance reeIntermediateNormalizationChart_open (n : ℕ) : IsOpenImmersion (reeIntermediateNormalizationChart n) :=
  inferInstanceAs (IsOpenImmersion ((reeIntermediateNormalizationModelIso n).inv ≫
    pullback.fst (reeIntermediateCurve n) (reeQuotientAffineBaseChart n)))

set_option backward.isDefEq.respectTransparency false in
theorem reeIntermediateNormalizationChart_generic (n : ℕ) :
    Spec.map (CommRingCat.ofHom (algebraMap (reeIntermediateNormalization n) (Base n))) ≫
      reeIntermediateNormalizationChart n = baseGenericPoint n := by
  rw [← reeIntermediateNormalizationModelIso_generic]
  change (_ ≫ (reeIntermediateNormalizationModelIso n).hom) ≫
    ((reeIntermediateNormalizationModelIso n).inv ≫ _) = _
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem reeIntermediateNormalizationChart_over (n : ℕ) :
    reeIntermediateNormalizationChart n ≫ reeIntermediateCurve n =
      Spec.map (CommRingCat.ofHom
        (algebraMap (reeQuotientPolynomialRing n) (reeIntermediateNormalization n))) ≫
          reeQuotientAffineBaseChart n := by
  have h := congrArg (fun a => (reeIntermediateNormalizationModelIso n).inv ≫ a)
    (reeIntermediateNormalizationModelIso_over n)
  have hs : (reeIntermediateNormalizationModelIso n).inv ≫
      pullback.snd (reeIntermediateCurve n) (reeQuotientAffineBaseChart n) =
        Spec.map (CommRingCat.ofHom
          (algebraMap (reeQuotientPolynomialRing n) (reeIntermediateNormalization n))) := by
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using h.symm
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun a => (reeIntermediateNormalizationModelIso n).inv ≫ a)
      (pullback.condition (f := reeIntermediateCurve n) (g := reeQuotientAffineBaseChart n))).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (fun a => a ≫ reeQuotientAffineBaseChart n) hs)))

end Ree.RationalEquationField
