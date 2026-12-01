/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalInfinityNormalization
public import Ree.RationalAffineChart

@[expose] public noncomputable section

/-! The complementary affine normalization cover, finite flat and
surjective over k[t⁻¹]. Compatibility on the overlap is separate. -/

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry

-- Prove this with an abstract module so integral-algebra instances do
-- not trigger a search for an action of the ambient fraction field.
private theorem faithfullyFlatFree (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] [Nontrivial M] [Module.Free R M] : Module.FaithfullyFlat R M :=
  Module.FaithfullyFlat.of_linearEquiv R _ (Module.Free.chooseBasis R M).repr

def infinityChart (n : ℕ) : Scheme := Spec (.of (infinityNormalization n))

def infinityBaseScheme (n : ℕ) : Scheme := Spec (.of (infinityBase n))

def infinityCoverMap (n : ℕ) : infinityChart n ⟶ infinityBaseScheme n :=
  Spec.map (CommRingCat.ofHom (algebraMap (infinityBase n) (infinityNormalization n)))

instance infinityCoverMap_finite (n : ℕ) : IsFinite (infinityCoverMap n) :=
  (IsFinite.SpecMap_iff
    (CommRingCat.ofHom (algebraMap (infinityBase n) (infinityNormalization n)))).mpr
      (RingHom.finite_algebraMap.mpr (infinityNormalization_finite n))

theorem infinityCoverMap_flat_surjective (n : ℕ) :
    Flat (infinityCoverMap n) ∧ Surjective (infinityCoverMap n) :=
  (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (algebraMap (infinityBase n) (infinityNormalization n)))).mpr
      ((RingHom.faithfullyFlat_algebraMap_iff
        (R := infinityBase n) (S := infinityNormalization n)).mpr
          (faithfullyFlatFree (infinityBase n) (infinityNormalization n)))

end Ree.RationalEquationField
