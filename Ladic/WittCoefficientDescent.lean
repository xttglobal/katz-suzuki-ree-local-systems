/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ProetaleCover
import Suzuki.WittCoverTorsor

/-! # Coefficient descent for the AS-Witt torsor

The previously constructed finite étale AS-Witt covering scheme defines
an object of the small pro-étale site. Its cyclic deck action and
canonical torsor comparison verify both covering conditions of descent.
Thus the invariant coefficient direct image is canonically the base
integral coefficient sheaf. This is descent for the trivial coefficient
representation; nontrivial character sheaves, their local freeness and
Fourier cohomology are not asserted here.
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
namespace Ladic
open Suzuki
variable {A : Type u} [CommRing A] [Nontrivial A] [CharP A 2]

noncomputable def wittProetaleObject (f : W₂ A) : (Spec (.of A)).ProEt :=
  ProEt.mk (wittCoverMap f)

noncomputable def wittProetaleTranslation (f : W₂ A) (d : Multiplicative (ZMod 4)) :
    wittProetaleObject f ⟶ wittProetaleObject f :=
  MorphismProperty.Over.homMk (wittCoverTranslation f d) (wittCoverTranslation_over f d)

theorem wittProetaleTranslation_one (f : W₂ A) :
    wittProetaleTranslation f 1 = 𝟙 _ := by
  apply MorphismProperty.Over.Hom.ext
  exact wittCoverTranslation_one f

theorem wittProetaleTranslation_mul (f : W₂ A) (d e : Multiplicative (ZMod 4)) :
    wittProetaleTranslation f (d * e) =
      wittProetaleTranslation f d ≫ wittProetaleTranslation f e := by
  apply MorphismProperty.Over.Hom.ext
  exact wittCoverTranslation_mul f d e

noncomputable def wittProetaleAut (f : W₂ A) (d : Multiplicative (ZMod 4)) :
    Aut (wittProetaleObject f) where
  hom := wittProetaleTranslation f d⁻¹
  inv := wittProetaleTranslation f d
  hom_inv_id := by rw [← wittProetaleTranslation_mul, inv_mul_cancel, wittProetaleTranslation_one]
  inv_hom_id := by rw [← wittProetaleTranslation_mul, mul_inv_cancel, wittProetaleTranslation_one]

noncomputable def wittProetaleAction (f : W₂ A) :
    Multiplicative (ZMod 4) →* Aut (wittProetaleObject f) where
  toFun := wittProetaleAut f
  map_one' := by
    apply Iso.ext
    change wittProetaleTranslation f (1 : Multiplicative (ZMod 4))⁻¹ = 𝟙 _
    rw [inv_one, wittProetaleTranslation_one]
  map_mul' d e := by
    apply Iso.ext
    change wittProetaleTranslation f (d * e)⁻¹ =
      wittProetaleTranslation f e⁻¹ ≫ wittProetaleTranslation f d⁻¹
    rw [mul_inv_rev, wittProetaleTranslation_mul]

theorem wittProetaleObject_coversTop (f : W₂ A) :
    (ProEt.topology (Spec (.of A))).CoversTop (fun _ : Unit => wittProetaleObject f) := by
  haveI : Etale (wittProetaleObject f).hom := inferInstanceAs (Etale (wittCoverMap f))
  haveI : Surjective (wittProetaleObject f).hom := inferInstanceAs (Surjective (wittCoverMap f))
  exact proetale_etale_surjective_coversTop _

theorem wittProetaleDeckMap_comp (f : W₂ A) :
    proetaleDeckMap (wittProetaleAction f) ≫
      (proetaleProdIsoPullback (wittProetaleObject f) (wittProetaleObject f)).hom =
        wittCoverTorsorMap f := by
  apply Sigma.hom_ext
  intro d
  apply pullback.hom_ext
  · simp only [proetaleDeckMap, Sigma.ι_desc_assoc, Category.assoc,
      proetaleProdIsoPullback_hom_fst]
    exact ((ProEt.forget (Spec (.of A)) ⋙ Over.forget _).congr_map
      (prod.lift_fst (𝟙 (wittProetaleObject f)) ((wittProetaleAction f) d).inv)).trans
      (wittCoverTorsorMap_ι_fst f d).symm
  · simp only [proetaleDeckMap, Sigma.ι_desc_assoc, Category.assoc,
      proetaleProdIsoPullback_hom_snd]
    exact ((ProEt.forget (Spec (.of A)) ⋙ Over.forget _).congr_map
      (prod.lift_snd (𝟙 (wittProetaleObject f)) ((wittProetaleAction f) d).inv)).trans
      (wittCoverTorsorMap_ι_snd f d).symm

instance wittProetaleDeckMap_isIso (f : W₂ A) :
    IsIso (proetaleDeckMap (wittProetaleAction f)) := by
  haveI : IsIso (proetaleDeckMap (wittProetaleAction f) ≫
      (proetaleProdIsoPullback (wittProetaleObject f) (wittProetaleObject f)).hom) := by
    rw [wittProetaleDeckMap_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    (proetaleProdIsoPullback (wittProetaleObject f) (wittProetaleObject f)).hom

theorem wittProetale_deckGraphsCover (f : W₂ A) :
    DeckGraphsCover (J := ProEt.topology (Spec (.of A))) (wittProetaleAction f) :=
  proetale_deckGraphsCover_of_isIso _

/-- The invariant integral coefficient sheaf of the concrete AS-Witt torsor
is canonically the coefficient sheaf on its base. -/
noncomputable def wittIntegralInvariantIso (f : W₂ A) (ℓ : ℕ) [Fact ℓ.Prime] :
    SheafOfModules.unit (integralCoefficients (Spec (.of A)) ℓ) ≅
      invariantSheaf (coveringGroupAction (integralCoefficients (Spec (.of A)) ℓ)
        (wittProetaleObject f) (wittProetaleAction f)) :=
  coefficientCoveringInvariantsIso _ _ (wittProetaleObject_coversTop f)
    (wittProetale_deckGraphsCover f)

end Ladic
