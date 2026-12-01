/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalGenericFiber
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

@[expose] public noncomputable section

/-! The equation model's finite flat local cover, its generic fiber, and
its geometric closed point. These are local schemes, not a projective
curve or a Gross-cover identification. -/

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry

def localScheme (n : ℕ) : Scheme := Spec (.of (valuationRing n))

def localBaseScheme (n : ℕ) : Scheme := Spec (.of (baseValuationRing n))

def localCover (n : ℕ) : localScheme n ⟶ localBaseScheme n :=
  Spec.map (CommRingCat.ofHom (algebraMap (baseValuationRing n) (valuationRing n)))

instance localCover_finite (n : ℕ) : IsFinite (localCover n) :=
  (IsFinite.SpecMap_iff
    (CommRingCat.ofHom (algebraMap (baseValuationRing n) (valuationRing n)))).mpr
    (RingHom.finite_algebraMap.mpr (valuationRing_finite n))

theorem localCover_flat_surjective (n : ℕ) : Flat (localCover n) ∧ Surjective (localCover n) :=
  (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (algebraMap (baseValuationRing n) (valuationRing n)))).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)

instance localCover_flat (n : ℕ) : Flat (localCover n) := (localCover_flat_surjective n).1

instance localCover_surjective (n : ℕ) : Surjective (localCover n) :=
  (localCover_flat_surjective n).2

def genericPointMap (n : ℕ) : Spec (.of (embeddedField n)) ⟶ localScheme n :=
  Spec.map (CommRingCat.ofHom (algebraMap (valuationRing n) (embeddedField n)))

def genericBaseMap (n : ℕ) : Spec (.of (Base n)) ⟶ localBaseScheme n :=
  Spec.map (CommRingCat.ofHom (algebraMap (baseValuationRing n) (Base n)))

def genericCover (n : ℕ) : Spec (.of (embeddedField n)) ⟶ Spec (.of (Base n)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Base n) (embeddedField n)))

/-- The local cover has the equation field as its scheme-theoretic generic fiber. -/
theorem localCover_genericFiber (n : ℕ) :
    IsPullback (genericPointMap n) (genericCover n) (localCover n) (genericBaseMap n) :=
  isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout (baseValuationRing n) (valuationRing n)
      (Base n) (embeddedField n))

def geometricResidue (n : ℕ) : valuationRing n →+* LaurentTower.Constants n :=
  (residueEquiv n).symm.toRingHom.comp (IsLocalRing.residue (valuationRing n))

theorem geometricResidue_surjective (n : ℕ) : Function.Surjective (geometricResidue n) :=
  (residueEquiv n).symm.surjective.comp IsLocalRing.residue_surjective

def geometricClosedPoint (n : ℕ) : Spec (.of (LaurentTower.Constants n)) ⟶ localScheme n :=
  Spec.map (CommRingCat.ofHom (geometricResidue n))

instance geometricClosedPoint_closedImmersion (n : ℕ) :
    IsClosedImmersion (geometricClosedPoint n) :=
  IsClosedImmersion.spec_of_surjective _ (geometricResidue_surjective n)

def constantsStructureMap (n : ℕ) : localScheme n ⟶ Spec (.of (LaurentTower.Constants n)) :=
  Spec.map (CommRingCat.ofHom (constantIntegralMap n))

theorem geometricClosedPoint_section (n : ℕ) :
    geometricClosedPoint n ≫ constantsStructureMap n = 𝟙 _ := by
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  exact (residueEquiv n).symm_apply_apply a

def localSchemeAutomorphism (n : ℕ) (σ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    localScheme n ≅ localScheme n :=
  Scheme.Spec.mapIso (integralAutomorphism n σ).toCommRingCatIso.op

theorem localSchemeAutomorphism_fixes_closedPoint (n : ℕ)
    (σ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    geometricClosedPoint n ≫ (localSchemeAutomorphism n σ).hom = geometricClosedPoint n := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact congrArg (residueEquiv n).symm (automorphism_residue n σ x)

end Ree.RationalEquationField
