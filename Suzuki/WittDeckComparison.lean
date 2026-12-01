/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittDeck
import Suzuki.WittAlgebraTranslation
import Suzuki.WittAlgebraBaseChange

/-! The phase changes and scalar-extension maps respect the same constant
Witt deck translations. These are equalities of algebra maps, proved on
the universal Witt solutions.
-/

namespace Suzuki

variable {A : Type*} [CommRing A] [Nontrivial A] [CharP A 2]

theorem wittAlgebra_deck_equivariant (f g : W₂ A) (e : WittAlgebra f →ₐ[A] WittAlgebra g)
    (b : W₂ A) (he : W₂.map e.toRingHom (wittUniversal f) =
      wittUniversal g + W₂.map (algebraMap A (WittAlgebra g)) b) (d : W₂ (ZMod 2)) :
    e.comp (wittDeckMap f d) = (wittDeckMap g d).comp e := by
  apply wittAlgebra_hom_ext_universal f
  change W₂.map (e.toRingHom.comp (wittDeckMap f d).toRingHom) (wittUniversal f) =
    W₂.map ((wittDeckMap g d).toRingHom.comp e.toRingHom) (wittUniversal f)
  simp only [← W₂.map_comp, wittDeckMap_universal, map_add, he, W₂.map_algebraMap]
  abel

theorem wittTranslationForward_deck (f b : W₂ A) (d : W₂ (ZMod 2)) :
    (wittTranslationForward f b).comp (wittDeckMap (f + W₂.artinSchreier b) d) =
      (wittDeckMap f d).comp (wittTranslationForward f b) :=
  wittAlgebra_deck_equivariant _ _ _ b (wittTranslationForward_universal f b) d

variable {B : Type*} [CommRing B] [Nontrivial B] [CharP B 2] [Algebra A B]

theorem wittBaseChangeHom_deck (f : W₂ A) (d : W₂ (ZMod 2)) :
    (wittBaseChangeHom (B := B) f).comp (wittDeckMap f d) =
      ((wittDeckMap (W₂.map (algebraMap A B) f) d).restrictScalars A).comp (wittBaseChangeHom f) := by
  apply wittAlgebra_hom_ext_universal f
  change W₂.map ((wittBaseChangeHom f).toRingHom.comp (wittDeckMap f d).toRingHom) (wittUniversal f) =
    W₂.map ((wittDeckMap (W₂.map (algebraMap A B) f) d).toRingHom.comp
      (wittBaseChangeHom f).toRingHom) (wittUniversal f)
  simp only [← W₂.map_comp, wittDeckMap_universal, map_add, wittBaseChangeHom_universal,
    wittConstant_natural]

end Suzuki
