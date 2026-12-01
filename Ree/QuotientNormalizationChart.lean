/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuotientNormalizationClosedFiber
public import Ree.GrossQuotientFinite
public import Ladic.AffineNormalizationModel

/-! Identify the affine preimage of the full Ree quotient with the
finite normalization already constructed inside the equation field. Both
the generic map and the morphism to the quotient base are retained. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

def reeQuotientAffineBaseIso (n : ℕ) :
    Spec (.of (reeQuotientPolynomialRing n)) ≅ Spec (.of (PolynomialBase n)) :=
  Scheme.Spec.mapIso (reeQuotientPolynomialEquiv n).toRingEquiv.toCommRingCatIso.op

def reeQuotientAffineBaseChart (n : ℕ) :
    Spec (.of (reeQuotientPolynomialRing n)) ⟶ gluedBaseScheme n :=
  (reeQuotientAffineBaseIso n).hom ≫ affineBaseToGlued n

set_option backward.isDefEq.respectTransparency false in
instance reeQuotientAffineBaseChart_open (n : ℕ) : IsOpenImmersion (reeQuotientAffineBaseChart n) := by
  letI : IsOpenImmersion (X := Spec (.of (PolynomialBase n))) (affineBaseToGlued n) :=
    affineBaseToGlued_open n
  exact inferInstanceAs (IsOpenImmersion ((reeQuotientAffineBaseIso n).hom ≫ affineBaseToGlued n))

theorem reeQuotientPolynomialEquiv_embedding (n : ℕ) :
    (algebraMap (reeQuotientPolynomialRing n) (embeddedField n)).comp
      (reeQuotientPolynomialEquiv n).toRingHom = reeQuotientPolynomialEmbedding n := by
  apply RingHom.ext
  intro P
  exact congrArg (fun z : reeInvariantField n => (z : embeddedField n))
    (reeQuotientPolynomialEquiv_apply n P)

set_option backward.isDefEq.respectTransparency false in
theorem reeQuotientAffineBaseChart_generic (n : ℕ) :
    equationGenericPoint n ≫ reeQuotientCurve n =
      Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientPolynomialRing n) (embeddedField n))) ≫
        reeQuotientAffineBaseChart n := by
  rw [reeQuotientCurve_generic]
  change Spec.map (CommRingCat.ofHom (reeQuotientPolynomialEmbedding n)) ≫ affineBaseToGlued n =
    Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientPolynomialRing n) (embeddedField n))) ≫
      (Spec.map (CommRingCat.ofHom (reeQuotientPolynomialEquiv n).toRingHom) ≫ affineBaseToGlued n)
  rw [← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun a => Spec.map (CommRingCat.ofHom a) ≫ affineBaseToGlued n)
    (reeQuotientPolynomialEquiv_embedding n).symm

def reeQuotientAffinePreimage (n : ℕ) : Scheme :=
  pullback (reeQuotientCurve n) (reeQuotientAffineBaseChart n)

def reeQuotientAffineGenericLift (n : ℕ) :
    Spec (.of (embeddedField n)) ⟶ reeQuotientAffinePreimage n :=
  pullback.lift (equationGenericPoint n)
    (Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientPolynomialRing n) (embeddedField n))))
    (reeQuotientAffineBaseChart_generic n)

theorem reeQuotientNormalizationModel_iso_exists (n : ℕ) :
    ∃ E : reeQuotientAffinePreimage n ≅ Spec (.of (reeQuotientNormalization n)),
      E.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap (reeQuotientPolynomialRing n) (reeQuotientNormalization n))) =
          pullback.snd (reeQuotientCurve n) (reeQuotientAffineBaseChart n) ∧
      reeQuotientAffineGenericLift n ≫ E.hom =
        Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientNormalization n) (embeddedField n))) :=
  Ladic.proper_affine_normalization_iso (.of (reeQuotientPolynomialRing n))
    (.of (reeQuotientNormalization n)) (embeddedField n)
    (reeQuotientCurve n) (reeQuotientAffineBaseChart n)
    (gluedScheme_stalk_valuationRing n) (equationGenericIso n)
    (reeQuotientAffineBaseChart_generic n)

def reeQuotientNormalizationModelIso (n : ℕ) :
    reeQuotientAffinePreimage n ≅ Spec (.of (reeQuotientNormalization n)) :=
  (reeQuotientNormalizationModel_iso_exists n).choose

theorem reeQuotientNormalizationModelIso_over (n : ℕ) :
    (reeQuotientNormalizationModelIso n).hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (reeQuotientPolynomialRing n) (reeQuotientNormalization n))) =
        pullback.snd (reeQuotientCurve n) (reeQuotientAffineBaseChart n) :=
  (reeQuotientNormalizationModel_iso_exists n).choose_spec.1

theorem reeQuotientNormalizationModelIso_generic (n : ℕ) :
    reeQuotientAffineGenericLift n ≫ (reeQuotientNormalizationModelIso n).hom =
      Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientNormalization n) (embeddedField n))) :=
  (reeQuotientNormalizationModel_iso_exists n).choose_spec.2

def reeQuotientNormalizationChart (n : ℕ) :
    Spec (.of (reeQuotientNormalization n)) ⟶ gluedScheme n :=
  (reeQuotientNormalizationModelIso n).inv ≫
    pullback.fst (reeQuotientCurve n) (reeQuotientAffineBaseChart n)

set_option backward.isDefEq.respectTransparency false in
instance reeQuotientNormalizationChart_open (n : ℕ) : IsOpenImmersion (reeQuotientNormalizationChart n) :=
  inferInstanceAs (IsOpenImmersion ((reeQuotientNormalizationModelIso n).inv ≫
    pullback.fst (reeQuotientCurve n) (reeQuotientAffineBaseChart n)))

set_option backward.isDefEq.respectTransparency false in
theorem reeQuotientNormalizationChart_generic (n : ℕ) :
    Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientNormalization n) (embeddedField n))) ≫
      reeQuotientNormalizationChart n = equationGenericPoint n := by
  rw [← reeQuotientNormalizationModelIso_generic]
  change (_ ≫ (reeQuotientNormalizationModelIso n).hom) ≫
    ((reeQuotientNormalizationModelIso n).inv ≫ _) = _
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem reeQuotientNormalizationChart_over (n : ℕ) :
    reeQuotientNormalizationChart n ≫ reeQuotientCurve n =
      Spec.map (CommRingCat.ofHom
        (algebraMap (reeQuotientPolynomialRing n) (reeQuotientNormalization n))) ≫
          reeQuotientAffineBaseChart n := by
  have h := congrArg (fun a => (reeQuotientNormalizationModelIso n).inv ≫ a)
    (reeQuotientNormalizationModelIso_over n)
  have hs : (reeQuotientNormalizationModelIso n).inv ≫
      pullback.snd (reeQuotientCurve n) (reeQuotientAffineBaseChart n) =
        Spec.map (CommRingCat.ofHom
          (algebraMap (reeQuotientPolynomialRing n) (reeQuotientNormalization n))) := by
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using h.symm
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun a => (reeQuotientNormalizationModelIso n).inv ≫ a)
      (pullback.condition (f := reeQuotientCurve n) (g := reeQuotientAffineBaseChart n))).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (fun a => a ≫ reeQuotientAffineBaseChart n) hs)))

end Ree.RationalEquationField
