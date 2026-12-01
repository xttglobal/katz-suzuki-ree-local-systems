/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittAlgebra
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-! The presented Witt algebra defines a surjective finite étale morphism
of affine schemes. Its rank is four at every point of the base scheme.
-/

namespace Suzuki

open CategoryTheory AlgebraicGeometry

universe u

variable {A : Type u} [CommRing A] [Nontrivial A] [CharP A 2]

noncomputable def wittCover (f : W₂ A) : Scheme := Spec (CommRingCat.of (WittAlgebra f))

noncomputable def wittCoverMap (f : W₂ A) : wittCover f ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (WittAlgebra f)))

instance wittCover_finite (f : W₂ A) : IsFinite (wittCoverMap f) := by
  change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A (WittAlgebra f))))
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

instance wittCover_etale (f : W₂ A) : AlgebraicGeometry.Etale (wittCoverMap f) := by
  change AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom (algebraMap A (WittAlgebra f))))
  rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)]
  exact RingHom.etale_algebraMap.mpr inferInstance

instance wittCover_surjective (f : W₂ A) : Surjective (wittCoverMap f) := by
  have hh : (algebraMap A (WittAlgebra f)).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  exact ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap A (WittAlgebra f)))).mpr hh).2

theorem wittCover_rank (f : W₂ A) (x : PrimeSpectrum A) : (wittCoverMap f).finrank x = 4 := by
  change (Spec.map (CommRingCat.ofHom (algebraMap A (WittAlgebra f)))).finrank x = 4
  rw [Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
  exact wittAlgebra_finrank f

end Suzuki
