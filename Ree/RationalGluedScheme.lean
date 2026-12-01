/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalOverlapScheme
public import Ladic.SchemeBinaryGluing

@[expose] public noncomputable section

/-! Glue the normalized charts and their base charts, then glue the
compatible cover maps. -/

namespace Ree.RationalEquationField

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

def gluedScheme (n : ℕ) : Scheme := pushout (overlapToAffine n) (overlapToInfinity n)

def gluedBaseScheme (n : ℕ) : Scheme :=
  pushout (overlapBaseToAffine n) (overlapBaseToInfinity n)

def affineToGlued (n : ℕ) : affineChart n ⟶ gluedScheme n := pushout.inl _ _

def infinityToGlued (n : ℕ) : infinityChart n ⟶ gluedScheme n := pushout.inr _ _

def affineBaseToGlued (n : ℕ) : affineBase n ⟶ gluedBaseScheme n := pushout.inl _ _

def infinityBaseToGlued (n : ℕ) : infinityBaseScheme n ⟶ gluedBaseScheme n := pushout.inr _ _

instance affineToGlued_open (n : ℕ) : IsOpenImmersion (affineToGlued n) :=
  (Ladic.binaryGluing_open (overlapToAffine n) (overlapToInfinity n)).1

instance infinityToGlued_open (n : ℕ) : IsOpenImmersion (infinityToGlued n) :=
  (Ladic.binaryGluing_open (overlapToAffine n) (overlapToInfinity n)).2

instance affineBaseToGlued_open (n : ℕ) : IsOpenImmersion (affineBaseToGlued n) :=
  (Ladic.binaryGluing_open (overlapBaseToAffine n) (overlapBaseToInfinity n)).1

instance infinityBaseToGlued_open (n : ℕ) : IsOpenImmersion (infinityBaseToGlued n) :=
  (Ladic.binaryGluing_open (overlapBaseToAffine n) (overlapBaseToInfinity n)).2

theorem gluedScheme_covered (n : ℕ) (z : gluedScheme n) :
    (∃ x, affineToGlued n x = z) ∨ (∃ y, infinityToGlued n y = z) :=
  Ladic.binaryGluing_jointly_surjective _ _ z

theorem gluedBaseScheme_covered (n : ℕ) (z : gluedBaseScheme n) :
    (∃ x, affineBaseToGlued n x = z) ∨ (∃ y, infinityBaseToGlued n y = z) :=
  Ladic.binaryGluing_jointly_surjective _ _ z

theorem cover_gluing_condition (n : ℕ) :
    overlapToAffine n ≫ (affineCoverMap n ≫ affineBaseToGlued n) =
      overlapToInfinity n ≫ (infinityCoverMap n ≫ infinityBaseToGlued n) := by
  rw [← Category.assoc, (affineCoverMap_overlap n).w,
    ← Category.assoc, (infinityCoverMap_overlap n).w]
  simp only [Category.assoc]
  exact congrArg (fun f => overlapCoverMap n ≫ f)
    (pushout.condition (f := overlapBaseToAffine n) (g := overlapBaseToInfinity n))

def gluedCoverMap (n : ℕ) : gluedScheme n ⟶ gluedBaseScheme n :=
  pushout.desc (affineCoverMap n ≫ affineBaseToGlued n)
    (infinityCoverMap n ≫ infinityBaseToGlued n) (cover_gluing_condition n)

theorem affineToGlued_cover (n : ℕ) :
    affineToGlued n ≫ gluedCoverMap n = affineCoverMap n ≫ affineBaseToGlued n :=
  pushout.inl_desc _ _ _

theorem infinityToGlued_cover (n : ℕ) :
    infinityToGlued n ≫ gluedCoverMap n = infinityCoverMap n ≫ infinityBaseToGlued n :=
  pushout.inr_desc _ _ _

theorem gluedCoverMap_surjective (n : ℕ) : Surjective (gluedCoverMap n) := by
  constructor
  intro z
  rcases gluedBaseScheme_covered n z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨x, rfl⟩ := (affineCoverMap_flat_surjective n).2.surj x
    refine ⟨affineToGlued n x, ?_⟩
    rw [← Scheme.Hom.comp_apply, affineToGlued_cover, Scheme.Hom.comp_apply]
  · obtain ⟨y, rfl⟩ := (infinityCoverMap_flat_surjective n).2.surj y
    refine ⟨infinityToGlued n y, ?_⟩
    rw [← Scheme.Hom.comp_apply, infinityToGlued_cover, Scheme.Hom.comp_apply]

end Ree.RationalEquationField
