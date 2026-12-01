/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleCover
public import Ladic.QuadraticKummerCoverTorsor

@[expose] public section

/-! The quadratic Kummer torsor in the small pro-etale site has an invertible deck map and covering
deck graphs. -/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
namespace Ladic
variable {A : Type u} [CommRing A] [Nontrivial A] [CharP A 3]

noncomputable def quadraticKummerProetaleTranslation (f : Aˣ) (d : ℤˣ) :
    quadraticKummerProetaleObject f ⟶ quadraticKummerProetaleObject f :=
  MorphismProperty.Over.homMk (quadraticKummerCoverTranslation f d) (quadraticKummerCoverTranslation_over f d)

omit [Nontrivial A] in
theorem quadraticKummerProetaleTranslation_one (f : Aˣ) :
    quadraticKummerProetaleTranslation f 1 = 𝟙 _ := by
  apply MorphismProperty.Over.Hom.ext
  exact quadraticKummerCoverTranslation_one f

omit [Nontrivial A] in
theorem quadraticKummerProetaleTranslation_mul (f : Aˣ) (d e : ℤˣ) :
    quadraticKummerProetaleTranslation f (d * e) =
      quadraticKummerProetaleTranslation f d ≫ quadraticKummerProetaleTranslation f e := by
  apply MorphismProperty.Over.Hom.ext
  exact quadraticKummerCoverTranslation_mul f d e

noncomputable def quadraticKummerProetaleAut (f : Aˣ) (d : ℤˣ) :
    Aut (quadraticKummerProetaleObject f) where
  hom := quadraticKummerProetaleTranslation f d⁻¹
  inv := quadraticKummerProetaleTranslation f d
  hom_inv_id := by rw [← quadraticKummerProetaleTranslation_mul, inv_mul_cancel, quadraticKummerProetaleTranslation_one]
  inv_hom_id := by rw [← quadraticKummerProetaleTranslation_mul, mul_inv_cancel, quadraticKummerProetaleTranslation_one]

noncomputable def quadraticKummerProetaleAction (f : Aˣ) :
    ℤˣ →* Aut (quadraticKummerProetaleObject f) where
  toFun := quadraticKummerProetaleAut f
  map_one' := by
    apply Iso.ext
    change quadraticKummerProetaleTranslation f (1 : ℤˣ)⁻¹ = 𝟙 _
    rw [inv_one, quadraticKummerProetaleTranslation_one]
  map_mul' d e := by
    apply Iso.ext
    change quadraticKummerProetaleTranslation f (d * e)⁻¹ =
      quadraticKummerProetaleTranslation f e⁻¹ ≫ quadraticKummerProetaleTranslation f d⁻¹
    rw [mul_inv_rev, quadraticKummerProetaleTranslation_mul]

omit [Nontrivial A] in
theorem quadraticKummerProetaleDeckMap_comp (f : Aˣ) :
    proetaleDeckMap (quadraticKummerProetaleAction f) ≫
      (proetaleProdIsoPullback (quadraticKummerProetaleObject f) (quadraticKummerProetaleObject f)).hom =
        quadraticKummerCoverTorsorMap f := by
  apply Sigma.hom_ext
  intro d
  apply pullback.hom_ext
  · simp only [proetaleDeckMap, Sigma.ι_desc_assoc, Category.assoc,
      proetaleProdIsoPullback_hom_fst]
    exact ((ProEt.forget (Spec (.of A)) ⋙ Over.forget _).congr_map
      (prod.lift_fst (𝟙 (quadraticKummerProetaleObject f)) ((quadraticKummerProetaleAction f) d).inv)).trans
      (quadraticKummerCoverTorsorMap_ι_fst f d).symm
  · simp only [proetaleDeckMap, Sigma.ι_desc_assoc, Category.assoc,
      proetaleProdIsoPullback_hom_snd]
    exact ((ProEt.forget (Spec (.of A)) ⋙ Over.forget _).congr_map
      (prod.lift_snd (𝟙 (quadraticKummerProetaleObject f)) ((quadraticKummerProetaleAction f) d).inv)).trans
      (quadraticKummerCoverTorsorMap_ι_snd f d).symm

instance quadraticKummerProetaleDeckMap_isIso (f : Aˣ) :
    IsIso (proetaleDeckMap (quadraticKummerProetaleAction f)) := by
  haveI : IsIso (proetaleDeckMap (quadraticKummerProetaleAction f) ≫
      (proetaleProdIsoPullback (quadraticKummerProetaleObject f) (quadraticKummerProetaleObject f)).hom) := by
    rw [quadraticKummerProetaleDeckMap_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    (proetaleProdIsoPullback (quadraticKummerProetaleObject f) (quadraticKummerProetaleObject f)).hom

theorem quadraticKummerProetale_deckGraphsCover (f : Aˣ) :
    DeckGraphsCover (J := ProEt.topology (Spec (.of A))) (quadraticKummerProetaleAction f) :=
  proetale_deckGraphsCover_of_isIso _

/-- The invariant integral coefficient sheaf of the concrete quadratic Kummer torsor
is canonically the coefficient sheaf on its base. -/
noncomputable def quadraticKummerIntegralInvariantIso (f : Aˣ) (ℓ : ℕ) [Fact ℓ.Prime] :
    SheafOfModules.unit (integralCoefficients (Spec (.of A)) ℓ) ≅
      invariantSheaf (coveringGroupAction (integralCoefficients (Spec (.of A)) ℓ)
        (quadraticKummerProetaleObject f) (quadraticKummerProetaleAction f)) :=
  coefficientCoveringInvariantsIso _ _ (quadraticKummerProetaleObject_coversTop f)
    (quadraticKummerProetale_deckGraphsCover f)

end Ladic
