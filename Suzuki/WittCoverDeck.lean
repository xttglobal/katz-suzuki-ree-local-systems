/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittCover
import Suzuki.WittDeck

/-! Constant Witt translations on the affine covering scheme. The
contravariant spectrum construction gives a right group action, and
every translation commutes with the covering morphism.
-/

namespace Suzuki

open CategoryTheory AlgebraicGeometry

universe u

variable {A : Type u} [CommRing A] [Nontrivial A] [CharP A 2]

noncomputable def wittCoverTranslationIso (f : W₂ A) (d : Multiplicative (ZMod 4)) :
    wittCover f ≅ wittCover f :=
  Scheme.Spec.mapIso (wittCyclicAction f d).toRingEquiv.toCommRingCatIso.op

noncomputable def wittCoverTranslation (f : W₂ A) (d : Multiplicative (ZMod 4)) :
    wittCover f ⟶ wittCover f := (wittCoverTranslationIso f d).hom

instance wittCoverTranslation_isIso (f : W₂ A) (d : Multiplicative (ZMod 4)) :
    IsIso (wittCoverTranslation f d) := inferInstanceAs (IsIso (wittCoverTranslationIso f d).hom)

theorem wittCoverTranslation_one (f : W₂ A) : wittCoverTranslation f 1 = 𝟙 (wittCover f) := by
  change Spec.map (CommRingCat.ofHom (wittCyclicAction f 1).toRingHom) = 𝟙 _
  rw [(wittCyclicAction f).map_one]
  exact Spec.map_id _

theorem wittCoverTranslation_mul (f : W₂ A) (d e : Multiplicative (ZMod 4)) :
    wittCoverTranslation f (d * e) = wittCoverTranslation f d ≫ wittCoverTranslation f e := by
  change Spec.map (CommRingCat.ofHom (wittCyclicAction f (d * e)).toRingHom) =
    Spec.map (CommRingCat.ofHom (wittCyclicAction f d).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (wittCyclicAction f e).toRingHom)
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact congrArg (fun σ : WittAlgebra f ≃ₐ[A] WittAlgebra f => σ x) ((wittCyclicAction f).map_mul d e)

theorem wittCoverTranslation_over (f : W₂ A) (d : Multiplicative (ZMod 4)) :
    wittCoverTranslation f d ≫ wittCoverMap f = wittCoverMap f := by
  change Spec.map (CommRingCat.ofHom (wittCyclicAction f d).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (WittAlgebra f))) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (wittCyclicAction f d).commutes x

end Suzuki
