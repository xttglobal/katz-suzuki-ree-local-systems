/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalActualPointCover
public import Ree.RationalCurveStalks
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Every constant-field automorphism of the rational function field
extends to the original proper rational base. In particular this constructs
the coordinate translations needed to normalize its branch points. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem baseRationalAutomorphism_exists (n : ℕ)
    (σ : Base n ≃ₐ[LaurentTower.Constants n] Base n) :
    ∃ E : gluedBaseScheme n ≅ gluedBaseScheme n,
      baseGenericPoint n ≫ E.hom =
        (Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op).hom ≫ baseGenericPoint n ∧
      E.hom ≫ baseStructure n = baseStructure n := by
  let s := Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op
  let e := (baseGenericIso n).symm ≪≫ s ≪≫ baseGenericIso n
  have hs : s.hom ≫ (baseGenericPoint n ≫ baseStructure n) =
      baseGenericPoint n ≫ baseStructure n := by
    rw [baseGenericPoint_constants]
    change Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (Base n))) = _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact σ.commutes c
  have he : e.hom ≫ ((gluedBaseScheme n).fromSpecStalk
      (genericPoint (gluedBaseScheme n)) ≫ baseStructure n) =
      (gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)) ≫
        baseStructure n := by
    apply (cancel_epi (baseGenericIso n).hom).mp
    simpa only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc, baseGenericPoint] using hs
  obtain ⟨E, hg, hE⟩ := Ladic.proper_genericIso_extends (baseStructure n)
    (gluedBaseScheme_stalk_valuationRing n) e he
  refine ⟨E, ?_, hE⟩
  have h := congrArg (fun t => (baseGenericIso n).hom ≫ t) hg
  simpa only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc, baseGenericPoint] using h

def baseRationalAutomorphism (n : ℕ)
    (σ : Base n ≃ₐ[LaurentTower.Constants n] Base n) :
    gluedBaseScheme n ≅ gluedBaseScheme n := (baseRationalAutomorphism_exists n σ).choose

theorem baseRationalAutomorphism_generic (n : ℕ)
    (σ : Base n ≃ₐ[LaurentTower.Constants n] Base n) :
    baseGenericPoint n ≫ (baseRationalAutomorphism n σ).hom =
      (Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op).hom ≫ baseGenericPoint n :=
  (baseRationalAutomorphism_exists n σ).choose_spec.1

theorem baseRationalAutomorphism_constants (n : ℕ)
    (σ : Base n ≃ₐ[LaurentTower.Constants n] Base n) :
    (baseRationalAutomorphism n σ).hom ≫ baseStructure n = baseStructure n :=
  (baseRationalAutomorphism_exists n σ).choose_spec.2

def baseCoordinateTranslation (n : ℕ) (c : LaurentTower.Constants n) :
    Base n ≃ₐ[LaurentTower.Constants n] Base n :=
  IsFractionRing.algEquivOfAlgEquiv (Polynomial.algEquivAevalXAddC c)

theorem baseCoordinateTranslation_polynomial (n : ℕ) (c : LaurentTower.Constants n)
    (p : PolynomialBase n) :
    baseCoordinateTranslation n c (algebraMap (PolynomialBase n) (Base n) p) =
      algebraMap (PolynomialBase n) (Base n) (Polynomial.algEquivAevalXAddC c p) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap _ p

def baseTranslationAutomorphism (n : ℕ) (c : LaurentTower.Constants n) :
    gluedBaseScheme n ≅ gluedBaseScheme n :=
  baseRationalAutomorphism n (baseCoordinateTranslation n c)

end Ree.RationalEquationField
