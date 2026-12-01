/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.QuadraticKummerCoverCore
public import Ladic.QuadraticKummerDeck

@[expose] public section

/-! Integer signs act on the quadratic Kummer cover over its base. -/

namespace Ladic

open CategoryTheory AlgebraicGeometry

universe u

variable {A : Type u} [CommRing A] [Nontrivial A] [CharP A 3]

noncomputable def quadraticKummerCoverTranslationIso (f : Aˣ) (d : ℤˣ) :
    quadraticKummerCover f ≅ quadraticKummerCover f :=
  Scheme.Spec.mapIso (quadraticKummerDeckAction (f : A) d).toRingEquiv.toCommRingCatIso.op

noncomputable def quadraticKummerCoverTranslation (f : Aˣ) (d : ℤˣ) :
    quadraticKummerCover f ⟶ quadraticKummerCover f := (quadraticKummerCoverTranslationIso f d).hom

instance quadraticKummerCoverTranslation_isIso (f : Aˣ) (d : ℤˣ) :
    IsIso (quadraticKummerCoverTranslation f d) := inferInstanceAs (IsIso (quadraticKummerCoverTranslationIso f d).hom)

omit [Nontrivial A] [CharP A 3] in
theorem quadraticKummerCoverTranslation_one (f : Aˣ) : quadraticKummerCoverTranslation f 1 = 𝟙 (quadraticKummerCover f) := by
  change Spec.map (CommRingCat.ofHom (quadraticKummerDeckAction (f : A) 1).toRingHom) = 𝟙 _
  rw [(quadraticKummerDeckAction (f : A)).map_one]
  exact Spec.map_id _

omit [Nontrivial A] [CharP A 3] in
theorem quadraticKummerCoverTranslation_mul (f : Aˣ) (d e : ℤˣ) :
    quadraticKummerCoverTranslation f (d * e) = quadraticKummerCoverTranslation f d ≫ quadraticKummerCoverTranslation f e := by
  change Spec.map (CommRingCat.ofHom (quadraticKummerDeckAction (f : A) (d * e)).toRingHom) =
    Spec.map (CommRingCat.ofHom (quadraticKummerDeckAction (f : A) d).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (quadraticKummerDeckAction (f : A) e).toRingHom)
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact congrArg (fun σ : QuadraticKummerAlgebra (f : A) ≃ₐ[A] QuadraticKummerAlgebra (f : A) => σ x) ((quadraticKummerDeckAction (f : A)).map_mul d e)

omit [Nontrivial A] [CharP A 3] in
theorem quadraticKummerCoverTranslation_over (f : Aˣ) (d : ℤˣ) :
    quadraticKummerCoverTranslation f d ≫ quadraticKummerCoverMap f = quadraticKummerCoverMap f := by
  change Spec.map (CommRingCat.ofHom (quadraticKummerDeckAction (f : A) d).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (QuadraticKummerAlgebra (f : A)))) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (quadraticKummerDeckAction (f : A) d).commutes x

end Ladic
