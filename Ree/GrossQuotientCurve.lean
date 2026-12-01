/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossRationalQuotient
public import Ree.RationalMarkedStabilizer
public import Ree.RationalCurveExtension

@[expose] public noncomputable section

/-! Construct the morphism from the proper equation curve to the rational curve
using the full Ree invariant field. This is a new map: the `gluedCoverMap`
is the Borel quotient. The map below is invariant under the entire concrete
Ree group. Properness and surjectivity follow from the generic map, not from
quotient data supplied as an assumption.

This is part of the geometry described in Gross §1, Corollary (b), following
Lusztig.
-/

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry TopologicalSpace

/-- The full-group quotient coordinate identifies a new rational subfield of
the equation field. -/
def reeQuotientFieldEmbedding (n : ℕ) :
    Base n →ₐ[LaurentTower.Constants n] embeddedField n :=
  (reeInvariantField n).val.comp (reeInvariantRationalEquiv n).toAlgHom

theorem reeQuotientFieldEmbedding_fixed (n : ℕ) (g : ReeMatrixGroup n) (x : Base n) :
    matrixFieldAction n g (reeQuotientFieldEmbedding n x) = reeQuotientFieldEmbedding n x :=
  (mem_reeInvariantField_iff n _).mp (reeInvariantRationalEquiv n x).property g

def reeQuotientPolynomialEmbedding (n : ℕ) : PolynomialBase n →+* embeddedField n :=
  (reeQuotientFieldEmbedding n).toRingHom.comp (algebraMap (PolynomialBase n) (Base n))

theorem reeQuotientPolynomialEmbedding_injective (n : ℕ) :
    Function.Injective (reeQuotientPolynomialEmbedding n) :=
  (reeQuotientFieldEmbedding n).injective.comp
    (IsFractionRing.injective (PolynomialBase n) (Base n))

/-- The generic morphism specified by the invariant quotient coordinate. -/
def reeQuotientGenericMap (n : ℕ) : Spec (.of (embeddedField n)) ⟶ gluedBaseScheme n :=
  Spec.map (CommRingCat.ofHom (reeQuotientPolynomialEmbedding n)) ≫ affineBaseToGlued n

set_option backward.isDefEq.respectTransparency false in
theorem reeQuotientGenericMap_constants (n : ℕ) :
    reeQuotientGenericMap n ≫ baseStructure n =
      Spec.map (CommRingCat.ofHom
        (algebraMap (LaurentTower.Constants n) (embeddedField n))) := by
  rw [reeQuotientGenericMap, Category.assoc, affineBase_structure]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change reeQuotientFieldEmbedding n
      (algebraMap (PolynomialBase n) (Base n)
        (algebraMap (LaurentTower.Constants n) (PolynomialBase n) c)) = _
  rw [← IsScalarTower.algebraMap_apply (LaurentTower.Constants n) (PolynomialBase n)
    (Base n)]
  exact (reeQuotientFieldEmbedding n).commutes c

theorem reeQuotientCurve_exists (n : ℕ) :
    ∃ f : gluedScheme n ⟶ gluedBaseScheme n,
      equationGenericPoint n ≫ f = reeQuotientGenericMap n ∧
      f ≫ baseStructure n = equationStructure n := by
  let q := (equationGenericIso n).inv ≫ reeQuotientGenericMap n
  have hq : q ≫ baseStructure n =
      (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n)) ≫ equationStructure n := by
    dsimp only [q]
    rw [Category.assoc, reeQuotientGenericMap_constants,
      ← equationGenericPoint_constants]
    change (equationGenericIso n).inv ≫
      (((equationGenericIso n).hom ≫ _) ≫ _) = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  obtain ⟨f, hf, _⟩ := Ladic.proper_genericMap_extends_unique
    (equationStructure n) (baseStructure n) (gluedScheme_stalk_valuationRing n) q hq
  refine ⟨f, ?_, hf.2⟩
  have h := congrArg (fun t => (equationGenericIso n).hom ≫ t) hf.1
  change (equationGenericIso n).hom ≫ (_ ≫ f) =
    (equationGenericIso n).hom ≫ ((equationGenericIso n).inv ≫ reeQuotientGenericMap n) at h
  have he : (equationGenericIso n).hom ≫
      (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n)) =
      equationGenericPoint n := rfl
  simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp, he] using h

/-- The full Ree quotient morphism of the proper equation curve. -/
def reeQuotientCurve (n : ℕ) : gluedScheme n ⟶ gluedBaseScheme n :=
  (reeQuotientCurve_exists n).choose

theorem reeQuotientCurve_generic (n : ℕ) :
    equationGenericPoint n ≫ reeQuotientCurve n = reeQuotientGenericMap n :=
  (reeQuotientCurve_exists n).choose_spec.1

theorem reeQuotientCurve_over_constants (n : ℕ) :
    reeQuotientCurve n ≫ baseStructure n = equationStructure n :=
  (reeQuotientCurve_exists n).choose_spec.2

instance reeQuotientCurve_proper (n : ℕ) : IsProper (reeQuotientCurve n) := by
  haveI : IsProper (reeQuotientCurve n ≫ baseStructure n) := by
    rw [reeQuotientCurve_over_constants]
    infer_instance
  exact IsProper.of_comp (reeQuotientCurve n) (baseStructure n)

set_option backward.isDefEq.respectTransparency false in
instance reeQuotientGenericMap_dominant (n : ℕ) : IsDominant (reeQuotientGenericMap n) := by
  letI : Nonempty (affineBase n) :=
    inferInstanceAs (Nonempty (Spec (.of (PolynomialBase n))))
  haveI : IsDominant (Spec.map (CommRingCat.ofHom (reeQuotientPolynomialEmbedding n))) :=
    ⟨by
      change DenseRange (PrimeSpectrum.comap (reeQuotientPolynomialEmbedding n))
      apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (reeQuotientPolynomialEmbedding_injective n)]
      exact bot_le⟩
  haveI : IsDominant (affineBaseToGlued n) := ⟨
    IsOpenMap.denseRange_of_isPreirreducibleSpace (affineBaseToGlued n)
      (affineBaseToGlued n).isOpenEmbedding.isOpenMap⟩
  exact inferInstanceAs (IsDominant
    (Spec.map (CommRingCat.ofHom (reeQuotientPolynomialEmbedding n)) ≫ affineBaseToGlued n))

instance reeQuotientCurve_dominant (n : ℕ) : IsDominant (reeQuotientCurve n) := by
  haveI : IsDominant (equationGenericPoint n ≫ reeQuotientCurve n) := by
    rw [reeQuotientCurve_generic]
    infer_instance
  exact IsDominant.of_comp (equationGenericPoint n) (reeQuotientCurve n)

instance reeQuotientCurve_surjective (n : ℕ) : Surjective (reeQuotientCurve n) :=
  surjective_of_isDominant_of_isClosed_range (reeQuotientCurve n)
    (reeQuotientCurve n).isClosedMap.isClosed_range

theorem reeQuotientGenericMap_invariant (n : ℕ) (g : ReeMatrixGroup n) :
    Spec.map (CommRingCat.ofHom (matrixFieldAction n g).toRingEquiv.toRingHom) ≫
      reeQuotientGenericMap n = reeQuotientGenericMap n := by
  rw [reeQuotientGenericMap, ← Category.assoc, ← Spec.map_comp]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact reeQuotientFieldEmbedding_fixed n g (algebraMap (PolynomialBase n) (Base n) x)

/-- Every element of the Ree action is a deck transformation of this curve
morphism, not merely of its generic field extension. -/
theorem reeQuotientCurve_invariant (n : ℕ) (g : ReeMatrixGroup n) :
    (matrixCurveAction n g).hom ≫ reeQuotientCurve n = reeQuotientCurve n := by
  apply Ladic.hom_eq_of_generic_eq
  apply (cancel_epi (equationGenericIso n).hom).mp
  have h : equationGenericPoint n ≫ ((matrixCurveAction n g).hom ≫ reeQuotientCurve n) =
      equationGenericPoint n ≫ reeQuotientCurve n := by
    rw [← Category.assoc, matrixCurveAction_generic, Category.assoc,
      reeQuotientCurve_generic]
    simpa only [map_inv] using reeQuotientGenericMap_invariant n g⁻¹
  change Spec.map (CommRingCat.ofHom (equationFunctionFieldEquiv n).toRingHom) ≫ _ =
    Spec.map (CommRingCat.ofHom (equationFunctionFieldEquiv n).toRingHom) ≫ _
  simpa only [equationGenericPoint, Category.assoc] using h

/-- The marked point's full Ree orbit lies over one quotient point. -/
theorem reeQuotientCurve_marked_orbit (n : ℕ) (g : ReeMatrixGroup n) :
    reeQuotientCurve n ((matrixCurveAction n g).hom (markedPoint n)) =
      reeQuotientCurve n (markedPoint n) :=
  congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f (markedPoint n))
    (reeQuotientCurve_invariant n g)

end Ree.RationalEquationField
