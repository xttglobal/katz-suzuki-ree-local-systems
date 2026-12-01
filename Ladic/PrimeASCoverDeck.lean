/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrimeASCoverCore
public import Ladic.PrimeASTranslation

@[expose] public section

/-! Prime-field translations on the affine covering scheme. The
contravariant spectrum construction gives a right group action, and
every translation commutes with the covering morphism.
-/

namespace Ladic

open CategoryTheory AlgebraicGeometry

universe u

variable (p : ℕ) [Fact p.Prime] {A : Type u} [CommRing A] [Nontrivial A] [CharP A p]

noncomputable def primeASCoverTranslationIso (f : A) (d : Multiplicative (ZMod p)) :
    primeASCover p f ≅ primeASCover p f :=
  Scheme.Spec.mapIso (primeASDeckAction p f d).toRingEquiv.toCommRingCatIso.op

noncomputable def primeASCoverTranslation (f : A) (d : Multiplicative (ZMod p)) :
    primeASCover p f ⟶ primeASCover p f := (primeASCoverTranslationIso p f d).hom

instance primeASCoverTranslation_isIso (f : A) (d : Multiplicative (ZMod p)) :
    IsIso (primeASCoverTranslation p f d) := inferInstanceAs (IsIso (primeASCoverTranslationIso p f d).hom)

theorem primeASCoverTranslation_one (f : A) : primeASCoverTranslation p f 1 = 𝟙 (primeASCover p f) := by
  change Spec.map (CommRingCat.ofHom (primeASDeckAction p f 1).toRingHom) = 𝟙 _
  rw [(primeASDeckAction p f).map_one]
  exact Spec.map_id _

theorem primeASCoverTranslation_mul (f : A) (d e : Multiplicative (ZMod p)) :
    primeASCoverTranslation p f (d * e) = primeASCoverTranslation p f d ≫ primeASCoverTranslation p f e := by
  change Spec.map (CommRingCat.ofHom (primeASDeckAction p f (d * e)).toRingHom) =
    Spec.map (CommRingCat.ofHom (primeASDeckAction p f d).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (primeASDeckAction p f e).toRingHom)
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact congrArg (fun σ : PrimeASAlgebra p f ≃ₐ[A] PrimeASAlgebra p f => σ x) ((primeASDeckAction p f).map_mul d e)

theorem primeASCoverTranslation_over (f : A) (d : Multiplicative (ZMod p)) :
    primeASCoverTranslation p f d ≫ primeASCoverMap p f = primeASCoverMap p f := by
  change Spec.map (CommRingCat.ofHom (primeASDeckAction p f d).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (PrimeASAlgebra p f))) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (primeASDeckAction p f d).commutes x

end Ladic
