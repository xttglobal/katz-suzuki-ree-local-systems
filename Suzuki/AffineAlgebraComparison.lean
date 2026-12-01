/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittCover

/-! Algebra isomorphisms induce affine scheme isomorphisms over the
specified base. This records the compatibility with the structure
morphism, in addition to the isomorphism of the total spaces.
-/

namespace Suzuki

open CategoryTheory AlgebraicGeometry

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]

noncomputable def affineAlgebraIso (e : B ≃ₐ[A] C) : Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of C) :=
  Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op

theorem affineAlgebraIso_over (e : B ≃ₐ[A] C) :
    (affineAlgebraIso e).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A C)) =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
  change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A C)) = _
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact e.symm.commutes x

def AffineAlgebraComparison (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] : Prop :=
  ∃ e : Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of C),
    e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A C)) =
      Spec.map (CommRingCat.ofHom (algebraMap A B))

theorem affineAlgebraComparison_of_equiv (e : B ≃ₐ[A] C) : AffineAlgebraComparison A B C :=
  ⟨affineAlgebraIso e, affineAlgebraIso_over e⟩

end Suzuki
