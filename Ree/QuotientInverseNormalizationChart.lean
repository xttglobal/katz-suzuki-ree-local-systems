/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuotientInversePolynomialNormalization
public import Ree.InverseTargetGenericChart
public import Ree.GrossQuotientFinite
public import Ladic.AffineNormalizationModel

/-! Identify the affine preimage of the full Ree quotient with the
finite normalization already constructed inside the equation field. Both
the generic map and the morphism to the quotient base are retained. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

def reeQuotientInverseAffineBaseIso (n : ℕ) :
    Spec (.of (reeQuotientInversePolynomialRing n)) ≅ Spec (.of (PolynomialBase n)) :=
  Scheme.Spec.mapIso (reeQuotientInversePolynomialEquiv n).toRingEquiv.toCommRingCatIso.op

def reeQuotientInverseAffineBaseChart (n : ℕ) :
    Spec (.of (reeQuotientInversePolynomialRing n)) ⟶ gluedBaseScheme n :=
  (reeQuotientInverseAffineBaseIso n).hom ≫ baseInversePolynomialChart n

set_option backward.isDefEq.respectTransparency false in
instance reeQuotientInverseAffineBaseChart_open (n : ℕ) : IsOpenImmersion (reeQuotientInverseAffineBaseChart n) := by
  letI : IsOpenImmersion (X := Spec (.of (PolynomialBase n))) (baseInversePolynomialChart n) :=
    baseInversePolynomialChart_open n
  exact inferInstanceAs (IsOpenImmersion ((reeQuotientInverseAffineBaseIso n).hom ≫ baseInversePolynomialChart n))

theorem reeQuotientInversePolynomialEquiv_embedding (n : ℕ) :
    (algebraMap (reeQuotientInversePolynomialRing n) (embeddedField n)).comp
      (reeQuotientInversePolynomialEquiv n).toRingHom = reeQuotientInversePolynomialEmbedding n := by
  apply RingHom.ext
  intro P
  exact congrArg (fun z : reeInvariantField n => (z : embeddedField n))
    (reeQuotientInversePolynomialEquiv_apply n P)

set_option backward.isDefEq.respectTransparency false in
theorem reeQuotientInverseAffineBaseChart_generic (n : ℕ) :
    equationGenericPoint n ≫ reeQuotientCurve n =
      Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientInversePolynomialRing n) (embeddedField n))) ≫
        reeQuotientInverseAffineBaseChart n := by
  rw [reeQuotientCurve_generic, ← reeQuotientInverseGenericMap_eq n]
  change Spec.map (CommRingCat.ofHom (reeQuotientInversePolynomialEmbedding n)) ≫ baseInversePolynomialChart n =
    Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientInversePolynomialRing n) (embeddedField n))) ≫
      (Spec.map (CommRingCat.ofHom (reeQuotientInversePolynomialEquiv n).toRingHom) ≫ baseInversePolynomialChart n)
  rw [← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun a => Spec.map (CommRingCat.ofHom a) ≫ baseInversePolynomialChart n)
    (reeQuotientInversePolynomialEquiv_embedding n).symm

def reeQuotientInverseAffinePreimage (n : ℕ) : Scheme :=
  pullback (reeQuotientCurve n) (reeQuotientInverseAffineBaseChart n)

def reeQuotientInverseAffineGenericLift (n : ℕ) :
    Spec (.of (embeddedField n)) ⟶ reeQuotientInverseAffinePreimage n :=
  pullback.lift (equationGenericPoint n)
    (Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientInversePolynomialRing n) (embeddedField n))))
    (reeQuotientInverseAffineBaseChart_generic n)

theorem reeQuotientInverseNormalizationModel_iso_exists (n : ℕ) :
    ∃ E : reeQuotientInverseAffinePreimage n ≅ Spec (.of (reeQuotientInverseNormalization n)),
      E.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n))) =
          pullback.snd (reeQuotientCurve n) (reeQuotientInverseAffineBaseChart n) ∧
      reeQuotientInverseAffineGenericLift n ≫ E.hom =
        Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientInverseNormalization n) (embeddedField n))) :=
  Ladic.proper_affine_normalization_iso (.of (reeQuotientInversePolynomialRing n))
    (.of (reeQuotientInverseNormalization n)) (embeddedField n)
    (reeQuotientCurve n) (reeQuotientInverseAffineBaseChart n)
    (gluedScheme_stalk_valuationRing n) (equationGenericIso n)
    (reeQuotientInverseAffineBaseChart_generic n)

def reeQuotientInverseNormalizationModelIso (n : ℕ) :
    reeQuotientInverseAffinePreimage n ≅ Spec (.of (reeQuotientInverseNormalization n)) :=
  (reeQuotientInverseNormalizationModel_iso_exists n).choose

theorem reeQuotientInverseNormalizationModelIso_over (n : ℕ) :
    (reeQuotientInverseNormalizationModelIso n).hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n))) =
        pullback.snd (reeQuotientCurve n) (reeQuotientInverseAffineBaseChart n) :=
  (reeQuotientInverseNormalizationModel_iso_exists n).choose_spec.1

theorem reeQuotientInverseNormalizationModelIso_generic (n : ℕ) :
    reeQuotientInverseAffineGenericLift n ≫ (reeQuotientInverseNormalizationModelIso n).hom =
      Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientInverseNormalization n) (embeddedField n))) :=
  (reeQuotientInverseNormalizationModel_iso_exists n).choose_spec.2

def reeQuotientInverseNormalizationChart (n : ℕ) :
    Spec (.of (reeQuotientInverseNormalization n)) ⟶ gluedScheme n :=
  (reeQuotientInverseNormalizationModelIso n).inv ≫
    pullback.fst (reeQuotientCurve n) (reeQuotientInverseAffineBaseChart n)

set_option backward.isDefEq.respectTransparency false in
instance reeQuotientInverseNormalizationChart_open (n : ℕ) : IsOpenImmersion (reeQuotientInverseNormalizationChart n) :=
  inferInstanceAs (IsOpenImmersion ((reeQuotientInverseNormalizationModelIso n).inv ≫
    pullback.fst (reeQuotientCurve n) (reeQuotientInverseAffineBaseChart n)))

set_option backward.isDefEq.respectTransparency false in
theorem reeQuotientInverseNormalizationChart_generic (n : ℕ) :
    Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientInverseNormalization n) (embeddedField n))) ≫
      reeQuotientInverseNormalizationChart n = equationGenericPoint n := by
  rw [← reeQuotientInverseNormalizationModelIso_generic]
  change (_ ≫ (reeQuotientInverseNormalizationModelIso n).hom) ≫
    ((reeQuotientInverseNormalizationModelIso n).inv ≫ _) = _
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem reeQuotientInverseNormalizationChart_over (n : ℕ) :
    reeQuotientInverseNormalizationChart n ≫ reeQuotientCurve n =
      Spec.map (CommRingCat.ofHom
        (algebraMap (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n))) ≫
          reeQuotientInverseAffineBaseChart n := by
  have h := congrArg (fun a => (reeQuotientInverseNormalizationModelIso n).inv ≫ a)
    (reeQuotientInverseNormalizationModelIso_over n)
  have hs : (reeQuotientInverseNormalizationModelIso n).inv ≫
      pullback.snd (reeQuotientCurve n) (reeQuotientInverseAffineBaseChart n) =
        Spec.map (CommRingCat.ofHom
          (algebraMap (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n))) := by
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using h.symm
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun a => (reeQuotientInverseNormalizationModelIso n).inv ≫ a)
      (pullback.condition (f := reeQuotientCurve n) (g := reeQuotientInverseAffineBaseChart n))).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (fun a => a ≫ reeQuotientInverseAffineBaseChart n) hs)))

end Ree.RationalEquationField
