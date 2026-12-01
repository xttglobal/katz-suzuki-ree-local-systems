/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalGluedFinite
public import Ladic.RationalOverlapTensor
public import Ladic.SchemeBinarySource

@[expose] public noncomputable section

/-! The glued schemes over their constant field. Both structure maps are
quasi-compact and locally of finite type. -/

namespace Ree.RationalEquationField

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

def constantsScheme (n : ℕ) : Scheme := Spec (.of (LaurentTower.Constants n))

def affineBaseConstants (n : ℕ) : affineBase n ⟶ constantsScheme n :=
  Spec.map (CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (PolynomialBase n)))

def infinityBaseConstants (n : ℕ) : infinityBaseScheme n ⟶ constantsScheme n :=
  Spec.map (CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (infinityBase n)))

theorem baseConstants_compatible (n : ℕ) :
    overlapBaseToAffine n ≫ affineBaseConstants n =
      overlapBaseToInfinity n ≫ infinityBaseConstants n := by
  change Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (overlapBase n))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (PolynomialBase n))) =
    Spec.map (CommRingCat.ofHom (algebraMap (infinityBase n) (overlapBase n))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (infinityBase n)))
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (Ladic.RationalChartOverlap.constants_compatible (LaurentTower.Constants n))

def baseStructure (n : ℕ) : gluedBaseScheme n ⟶ constantsScheme n :=
  pushout.desc (affineBaseConstants n) (infinityBaseConstants n) (baseConstants_compatible n)

theorem affineBase_structure (n : ℕ) :
    affineBaseToGlued n ≫ baseStructure n = affineBaseConstants n :=
  pushout.inl_desc _ _ _

theorem infinityBase_structure (n : ℕ) :
    infinityBaseToGlued n ≫ baseStructure n = infinityBaseConstants n :=
  pushout.inr_desc _ _ _

def equationStructure (n : ℕ) : gluedScheme n ⟶ constantsScheme n :=
  gluedCoverMap n ≫ baseStructure n

theorem affineChart_structure (n : ℕ) :
    affineToGlued n ≫ equationStructure n = affineCoverMap n ≫ affineBaseConstants n := by
  rw [equationStructure, ← Category.assoc, affineToGlued_cover,
    Category.assoc, affineBase_structure]

theorem infinityChart_structure (n : ℕ) :
    infinityToGlued n ≫ equationStructure n = infinityCoverMap n ≫ infinityBaseConstants n := by
  rw [equationStructure, ← Category.assoc, infinityToGlued_cover,
    Category.assoc, infinityBase_structure]

instance affineBaseConstants_finiteType (n : ℕ) : LocallyOfFiniteType (affineBaseConstants n) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)

instance infinityBaseConstants_finiteType (n : ℕ) :
    LocallyOfFiniteType (infinityBaseConstants n) := by
  have : Algebra.FiniteType (LaurentTower.Constants n) (infinityBase n) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr this)

instance baseStructure_finiteType (n : ℕ) : LocallyOfFiniteType (baseStructure n) := by
  apply Ladic.property_of_binary_source (@LocallyOfFiniteType)
    (affineBaseToGlued n) (infinityBaseToGlued n) (gluedBaseScheme_covered n)
  · rw [affineBase_structure]
    infer_instance
  · rw [infinityBase_structure]
    infer_instance

instance gluedBase_compact (n : ℕ) : CompactSpace (gluedBaseScheme n) := by
  letI : CompactSpace (affineBase n) :=
    inferInstanceAs (CompactSpace (Spec (.of (PolynomialBase n))))
  letI : CompactSpace (infinityBaseScheme n) :=
    inferInstanceAs (CompactSpace (Spec (.of (infinityBase n))))
  exact Ladic.compactSpace_of_binaryCover (affineBaseToGlued n) (infinityBaseToGlued n)
    (gluedBaseScheme_covered n)

instance baseStructure_quasiCompact (n : ℕ) : QuasiCompact (baseStructure n) := by
  letI : QuasiSeparatedSpace (constantsScheme n) :=
    inferInstanceAs (QuasiSeparatedSpace (Spec (.of (LaurentTower.Constants n))))
  infer_instance

instance equationStructure_finiteType (n : ℕ) : LocallyOfFiniteType (equationStructure n) :=
  inferInstanceAs (LocallyOfFiniteType (gluedCoverMap n ≫ baseStructure n))

instance equationStructure_quasiCompact (n : ℕ) : QuasiCompact (equationStructure n) :=
  inferInstanceAs (QuasiCompact (gluedCoverMap n ≫ baseStructure n))

end Ree.RationalEquationField
