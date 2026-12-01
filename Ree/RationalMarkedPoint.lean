/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalMarkedStalk

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry

theorem affineConstants_to_local (n : ℕ) (a : LaurentTower.Constants n) :
    algebraMap (affineNormalization n) (valuationRing n)
        (algebraMap (PolynomialBase n) (affineNormalization n) (Polynomial.C a)) =
      constantIntegralMap n a := by
  apply Subtype.ext
  change algebraMap (Base n) (embeddedField n)
      (algebraMap (PolynomialBase n) (Base n) (Polynomial.C a)) =
    algebraMap (Base n) (embeddedField n)
      (algebraMap (LaurentTower.Constants n) (Base n) a)
  exact congrArg (algebraMap (Base n) (embeddedField n))
    (IsScalarTower.algebraMap_apply (LaurentTower.Constants n) (PolynomialBase n) (Base n) a).symm

theorem localToAffine_constants (n : ℕ) :
    localToAffine n ≫ (affineCoverMap n ≫ affineBaseConstants n) =
      constantsStructureMap n := by
  change Spec.map (CommRingCat.ofHom (algebraMap (affineNormalization n) (valuationRing n))) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (affineNormalization n))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (LaurentTower.Constants n) (PolynomialBase n)))) =
    Spec.map (CommRingCat.ofHom (constantIntegralMap n))
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

theorem markedGeometricPoint_section (n : ℕ) :
    markedGeometricPoint n ≫ equationStructure n = 𝟙 (constantsScheme n) := by
  rw [markedGeometricPoint, Category.assoc, Category.assoc, affineChart_structure,
    localToAffine_constants]
  exact geometricClosedPoint_section n

instance markedGeometricPoint_closedImmersion (n : ℕ) :
    IsClosedImmersion (markedGeometricPoint n) := by
  letI : Subsingleton (constantsScheme n) :=
    inferInstanceAs (Subsingleton (Spec (.of (LaurentTower.Constants n))))
  exact isClosedImmersion_of_comp_eq_id (equationStructure n)
    (markedGeometricPoint n) (markedGeometricPoint_section n)

theorem markedPoint_isClosed (n : ℕ) : IsClosed ({markedPoint n} : Set (gluedScheme n)) := by
  have hr : Set.range (markedGeometricPoint n) = {markedPoint n} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact markedGeometricPoint_value n y
    · intro hx
      have hnonempty : Nonempty (constantsScheme n) :=
        inferInstanceAs (Nonempty (Spec (.of (LaurentTower.Constants n))))
      refine ⟨Classical.choice hnonempty, ?_⟩
      exact (markedGeometricPoint_value n _).trans hx.symm
  rw [← hr]
  exact (markedGeometricPoint n).isClosedEmbedding.isClosed_range

end Ree.RationalEquationField
