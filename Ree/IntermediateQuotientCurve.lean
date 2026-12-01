/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalBaseGenericPoint
public import Ree.GrossQuotientCurve
public import Ree.GrossIntermediateDegree

/-! The rational intermediate quotient morphism X/B → X/G, constructed
from the invariant-field inclusion and extended over every point. Its
composition with the Borel cover is the full Ree quotient, as an equality
of scheme morphisms. Quotient theory and the rationality statement are
classical; see Gross §1, Corollary (b), and its attribution to Lusztig. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace

def reeIntermediateFieldEmbedding (n : ℕ) :
    Base n →ₐ[LaurentTower.Constants n] Base n :=
  (reeInvariantInBase n).val.comp (RatFunc.Luroth.algEquiv (reeInvariantInBase_ne_bot n)).toAlgHom

theorem reeIntermediateFieldEmbedding_comp (n : ℕ) :
    (algebraMap (Base n) (embeddedField n)).comp (reeIntermediateFieldEmbedding n).toRingHom =
      (reeQuotientFieldEmbedding n).toRingHom := rfl

def reeIntermediateGenericMap (n : ℕ) : Spec (.of (Base n)) ⟶ gluedBaseScheme n :=
  Spec.map (CommRingCat.ofHom (reeIntermediateFieldEmbedding n).toRingHom) ≫ baseGenericPoint n

theorem reeIntermediateGenericMap_constants (n : ℕ) :
    reeIntermediateGenericMap n ≫ baseStructure n =
      Spec.map (CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (Base n))) := by
  rw [reeIntermediateGenericMap, Category.assoc, baseGenericPoint_constants]
  have he : CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (Base n)) ≫
      CommRingCat.ofHom (reeIntermediateFieldEmbedding n).toRingHom =
      CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (Base n)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact (reeIntermediateFieldEmbedding n).commutes
  exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map he)

theorem reeIntermediateCurve_exists (n : ℕ) :
    ∃ f : gluedBaseScheme n ⟶ gluedBaseScheme n,
      baseGenericPoint n ≫ f = reeIntermediateGenericMap n ∧
      f ≫ baseStructure n = baseStructure n := by
  let g := (baseGenericIso n).inv ≫ reeIntermediateGenericMap n
  have hg : g ≫ baseStructure n =
      (gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)) ≫ baseStructure n := by
    dsimp only [g]
    rw [Category.assoc, reeIntermediateGenericMap_constants, ← baseGenericPoint_constants]
    change (baseGenericIso n).inv ≫ (((baseGenericIso n).hom ≫ _) ≫ _) = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  obtain ⟨f, hf, _⟩ := base_genericMap_extends_unique n g hg
  refine ⟨f, ?_, hf.2⟩
  have h := congrArg (fun t => (baseGenericIso n).hom ≫ t) hf.1
  change (baseGenericIso n).hom ≫ (_ ≫ f) =
    (baseGenericIso n).hom ≫ ((baseGenericIso n).inv ≫ reeIntermediateGenericMap n) at h
  simpa only [baseGenericPoint, ← Category.assoc, Iso.hom_inv_id, Category.id_comp] using h

def reeIntermediateCurve (n : ℕ) : gluedBaseScheme n ⟶ gluedBaseScheme n :=
  (reeIntermediateCurve_exists n).choose

theorem reeIntermediateCurve_generic (n : ℕ) :
    baseGenericPoint n ≫ reeIntermediateCurve n = reeIntermediateGenericMap n :=
  (reeIntermediateCurve_exists n).choose_spec.1

theorem reeIntermediateCurve_over_constants (n : ℕ) :
    reeIntermediateCurve n ≫ baseStructure n = baseStructure n :=
  (reeIntermediateCurve_exists n).choose_spec.2

theorem gluedCover_generic_factor (n : ℕ) :
    equationGenericPoint n ≫ gluedCoverMap n =
      Spec.map (CommRingCat.ofHom (algebraMap (Base n) (embeddedField n))) ≫ baseGenericPoint n := by
  have he : (CommRingCat.ofHom (gluedCoverFunctionFieldMap n)) ≫
      CommRingCat.ofHom (equationFunctionFieldEquiv n).toRingHom =
      CommRingCat.ofHom (baseFunctionFieldEquiv n).toRingHom ≫
        CommRingCat.ofHom (algebraMap (Base n) (embeddedField n)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact gluedCoverFunctionFieldMap_apply n
  change (Spec.map (CommRingCat.ofHom (equationFunctionFieldEquiv n).toRingHom) ≫ _) ≫ _ = _
  rw [Category.assoc, ← Ladic.functionFieldMap_fromSpecStalk (gluedCoverMap n)
    (gluedCover_genericPoint n), ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (gluedCoverFunctionFieldMap n) ≫
    CommRingCat.ofHom (equationFunctionFieldEquiv n).toRingHom) ≫ _ = _
  rw [he, Spec.map_comp, Category.assoc]
  rfl

theorem reeIntermediateGenericMap_factor (n : ℕ) :
    Spec.map (CommRingCat.ofHom (algebraMap (Base n) (embeddedField n))) ≫
      reeIntermediateGenericMap n = reeQuotientGenericMap n := by
  rw [reeIntermediateGenericMap, ← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
    ((algebraMap (Base n) (embeddedField n)).comp
      (reeIntermediateFieldEmbedding n).toRingHom)) ≫ baseGenericPoint n = _
  rw [reeIntermediateFieldEmbedding_comp, baseGenericPoint_chart,
    ← Category.assoc, ← Spec.map_comp]
  rfl

theorem reeIntermediateCurve_factor (n : ℕ) :
    gluedCoverMap n ≫ reeIntermediateCurve n = reeQuotientCurve n := by
  apply Ladic.hom_eq_of_generic_eq
  apply (cancel_epi (equationGenericIso n).hom).mp
  change equationGenericPoint n ≫ (gluedCoverMap n ≫ reeIntermediateCurve n) =
    equationGenericPoint n ≫ reeQuotientCurve n
  rw [← Category.assoc, gluedCover_generic_factor, Category.assoc,
    reeIntermediateCurve_generic, reeIntermediateGenericMap_factor, reeQuotientCurve_generic]

instance reeIntermediateCurve_proper (n : ℕ) : IsProper (reeIntermediateCurve n) := by
  haveI : IsProper (reeIntermediateCurve n ≫ baseStructure n) := by
    rw [reeIntermediateCurve_over_constants]
    infer_instance
  exact IsProper.of_comp (reeIntermediateCurve n) (baseStructure n)

instance reeIntermediateCurve_surjective (n : ℕ) : Surjective (reeIntermediateCurve n) := by
  constructor
  intro y
  obtain ⟨x, hx⟩ := (reeQuotientCurve n).surjective y
  exact ⟨gluedCoverMap n x,
    (congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f x)
      (reeIntermediateCurve_factor n)).trans hx⟩

end Ree.RationalEquationField
