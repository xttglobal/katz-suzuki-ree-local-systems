/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleCover
public import Ladic.PrimeASCoverTorsor

@[expose] public section

/-! # Descent for the prime Artin–Schreier torsor
The canonical comparison in the small pro-étale site is an isomorphism.
Its deck graphs cover the product, and trivial coefficients descend.
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
namespace Ladic
variable (p : ℕ) [Fact p.Prime] {A : Type u} [CommRing A] [Nontrivial A] [CharP A p]

noncomputable def primeASProetaleTranslation (f : A) (d : Multiplicative (ZMod p)) :
    primeASProetaleObject p f ⟶ primeASProetaleObject p f :=
  MorphismProperty.Over.homMk (primeASCoverTranslation p f d) (primeASCoverTranslation_over p f d)

theorem primeASProetaleTranslation_one (f : A) :
    primeASProetaleTranslation p f 1 = 𝟙 _ := by
  apply MorphismProperty.Over.Hom.ext
  exact primeASCoverTranslation_one p f

theorem primeASProetaleTranslation_mul (f : A) (d e : Multiplicative (ZMod p)) :
    primeASProetaleTranslation p f (d * e) =
      primeASProetaleTranslation p f d ≫ primeASProetaleTranslation p f e := by
  apply MorphismProperty.Over.Hom.ext
  exact primeASCoverTranslation_mul p f d e

noncomputable def primeASProetaleAut (f : A) (d : Multiplicative (ZMod p)) :
    Aut (primeASProetaleObject p f) where
  hom := primeASProetaleTranslation p f d⁻¹
  inv := primeASProetaleTranslation p f d
  hom_inv_id := by rw [← primeASProetaleTranslation_mul, inv_mul_cancel, primeASProetaleTranslation_one]
  inv_hom_id := by rw [← primeASProetaleTranslation_mul, mul_inv_cancel, primeASProetaleTranslation_one]

noncomputable def primeASProetaleAction (f : A) :
    Multiplicative (ZMod p) →* Aut (primeASProetaleObject p f) where
  toFun := primeASProetaleAut p f
  map_one' := by
    apply Iso.ext
    change primeASProetaleTranslation p f (1 : Multiplicative (ZMod p))⁻¹ = 𝟙 _
    rw [inv_one, primeASProetaleTranslation_one]
  map_mul' d e := by
    apply Iso.ext
    change primeASProetaleTranslation p f (d * e)⁻¹ =
      primeASProetaleTranslation p f e⁻¹ ≫ primeASProetaleTranslation p f d⁻¹
    rw [mul_inv_rev, primeASProetaleTranslation_mul]

theorem primeASProetaleDeckMap_comp (f : A) :
    proetaleDeckMap (primeASProetaleAction p f) ≫
      (proetaleProdIsoPullback (primeASProetaleObject p f) (primeASProetaleObject p f)).hom =
        primeASCoverTorsorMap p f := by
  apply Sigma.hom_ext
  intro d
  apply pullback.hom_ext
  · simp only [proetaleDeckMap, Sigma.ι_desc_assoc, Category.assoc,
      proetaleProdIsoPullback_hom_fst]
    exact ((ProEt.forget (Spec (.of A)) ⋙ Over.forget _).congr_map
      (prod.lift_fst (𝟙 (primeASProetaleObject p f)) ((primeASProetaleAction p f) d).inv)).trans
      (primeASCoverTorsorMap_ι_fst p f d).symm
  · simp only [proetaleDeckMap, Sigma.ι_desc_assoc, Category.assoc,
      proetaleProdIsoPullback_hom_snd]
    exact ((ProEt.forget (Spec (.of A)) ⋙ Over.forget _).congr_map
      (prod.lift_snd (𝟙 (primeASProetaleObject p f)) ((primeASProetaleAction p f) d).inv)).trans
      (primeASCoverTorsorMap_ι_snd p f d).symm

instance primeASProetaleDeckMap_isIso (f : A) :
    IsIso (proetaleDeckMap (primeASProetaleAction p f)) := by
  haveI : IsIso (proetaleDeckMap (primeASProetaleAction p f) ≫
      (proetaleProdIsoPullback (primeASProetaleObject p f) (primeASProetaleObject p f)).hom) := by
    rw [primeASProetaleDeckMap_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    (proetaleProdIsoPullback (primeASProetaleObject p f) (primeASProetaleObject p f)).hom

theorem primeASProetale_deckGraphsCover (f : A) :
    DeckGraphsCover (J := ProEt.topology (Spec (.of A))) (primeASProetaleAction p f) :=
  proetale_deckGraphsCover_of_isIso _

/-- The invariant integral coefficient sheaf of the concrete Artin–Schreier torsor
is canonically the coefficient sheaf on its base. -/
noncomputable def primeASIntegralInvariantIso (f : A) (ℓ : ℕ) [Fact ℓ.Prime] :
    SheafOfModules.unit (integralCoefficients (Spec (.of A)) ℓ) ≅
      invariantSheaf (coveringGroupAction (integralCoefficients (Spec (.of A)) ℓ)
        (primeASProetaleObject p f) (primeASProetaleAction p f)) :=
  coefficientCoveringInvariantsIso _ _ (primeASProetaleObject_coversTop p f)
    (primeASProetale_deckGraphsCover p f)

end Ladic
