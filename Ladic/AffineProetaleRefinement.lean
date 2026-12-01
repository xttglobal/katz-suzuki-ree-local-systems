/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleQuasiCompactCover
public import Ladic.WeaklyEtaleRefinement
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A weakly étale algebra gives an affine object of the small site. -/
noncomputable def affineProetaleObject (R B : Type u) [CommRing R] [CommRing B]
    [Algebra R B] [Algebra.WeaklyEtale R B] : (Spec (.of R)).ProEt := by
  haveI : WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
    (weaklyEtale_spec_iff _).mpr ((ringHomWeaklyEtale_algebraMap_iff R B).mpr inferInstance)
  exact ProEt.mk (Spec.map (CommRingCat.ofHom (algebraMap R B)))

/-- A scalar tower supplies the morphism between affine objects. -/
noncomputable def affineProetaleMap (R B T : Type u)
    [CommRing R] [CommRing B] [CommRing T]
    [Algebra R B] [Algebra R T] [Algebra B T] [IsScalarTower R B T]
    [Algebra.WeaklyEtale R B] [Algebra.WeaklyEtale R T] :
    affineProetaleObject R T ⟶ affineProetaleObject R B :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap B T))) (by
    change Spec.map (CommRingCat.ofHom (algebraMap B T)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R B)) =
        Spec.map (CommRingCat.ofHom (algebraMap R T))
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R B T).symm)

/-- A faithfully flat map of affine small-site objects generates a
covering sieve. This applies to ind-étale covers without an étale
hypothesis. -/
theorem affineProetale_faithfullyFlat_cover (R B T : Type u)
    [CommRing R] [CommRing B] [CommRing T]
    [Algebra R B] [Algebra R T] [Algebra B T] [IsScalarTower R B T]
    [Algebra.WeaklyEtale R B] [Algebra.WeaklyEtale R T]
    [Module.FaithfullyFlat B T] :
    Sieve.generate (Presieve.singleton (affineProetaleMap R B T)) ∈
      ProEt.topology (Spec (.of R)) (affineProetaleObject R B) := by
  haveI : QuasiCompact (affineProetaleMap R B T).left := by
    change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap B T)))
    infer_instance
  haveI : Surjective (affineProetaleMap R B T).left := by
    change Surjective (Spec.map (CommRingCat.ofHom (algebraMap B T)))
    exact ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap B T))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)).2
  exact proetale_quasiCompact_surjective_cover _

/-- Every affine weakly étale object has a singleton covering refinement
whose coordinate ring is ind-étale over the base. The witness retains
faithful flatness and w-strict locality. -/
theorem affineProetale_exists_indEtale_cover (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] [Algebra.WeaklyEtale R B] :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T) (_ : Algebra B T)
      (_ : IsScalarTower R B T) (hi : IsIndEtale R T),
      IsIndEtale B T ∧ Module.FaithfullyFlat B T ∧ IsWStrictLocalRing T ∧
        letI := indEtale_weaklyEtale R T hi
        Sieve.generate (Presieve.singleton (affineProetaleMap R B T)) ∈
          ProEt.topology (Spec (.of R)) (affineProetaleObject R B) := by
  obtain ⟨T, hT, hRT, hBT, ht, hi, hBi, hf, hw⟩ :=
    weaklyEtale_exists_faithfullyFlat_indEtale R B
  letI := hT
  letI := hRT
  letI := hBT
  haveI := ht
  haveI := hf
  haveI := indEtale_weaklyEtale R T hi
  exact ⟨T, hT, hRT, hBT, ht, hi, hBi, hf, hw,
    affineProetale_faithfullyFlat_cover R B T⟩

end Ladic
