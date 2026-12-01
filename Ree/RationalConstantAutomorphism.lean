/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalGenericConstants
public import Ree.RationalCurveExtension
public import Ladic.SchemeIdentifiedGenericAutomorphism

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry

def equationGenericIso (n : ℕ) :
    Spec (.of (embeddedField n)) ≅ Spec (gluedScheme n).functionField :=
  Scheme.Spec.mapIso (equationFunctionFieldEquiv n).toCommRingCatIso.op

theorem constantFieldAutomorphism_extends (n : ℕ)
    (τ : embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n) :
    ∃ E : gluedScheme n ≅ gluedScheme n,
      equationGenericPoint n ≫ E.hom =
        Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom) ≫ equationGenericPoint n ∧
      E.hom ≫ equationStructure n = equationStructure n := by
  apply Ladic.proper_identifiedGenericIso_extends (equationStructure n)
    (gluedScheme_stalk_valuationRing n) (equationGenericIso n)
    (Scheme.Spec.mapIso τ.toRingEquiv.toCommRingCatIso.op)
  change Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom) ≫
    (equationGenericPoint n ≫ equationStructure n) =
      equationGenericPoint n ≫ equationStructure n
  have he : CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (embeddedField n)) ≫
      CommRingCat.ofHom τ.toRingEquiv.toRingHom =
        CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (embeddedField n)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact τ.commutes
  rw [equationGenericPoint_constants]
  exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map he)

def curveConstantAutomorphism (n : ℕ)
    (τ : embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n) :
    gluedScheme n ≅ gluedScheme n :=
  (constantFieldAutomorphism_extends n τ).choose

theorem curveConstantAutomorphism_generic (n : ℕ)
    (τ : embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n) :
    equationGenericPoint n ≫ (curveConstantAutomorphism n τ).hom =
      Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom) ≫ equationGenericPoint n :=
  (constantFieldAutomorphism_extends n τ).choose_spec.1

theorem curveConstantAutomorphism_over (n : ℕ)
    (τ : embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n) :
    (curveConstantAutomorphism n τ).hom ≫ equationStructure n = equationStructure n :=
  (constantFieldAutomorphism_extends n τ).choose_spec.2

end Ree.RationalEquationField
