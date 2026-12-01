/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.DeckDescent
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

@[expose] public section

/-! # Étale covers and deck graphs on the small pro-étale site

A jointly surjective étale family is covering. Products in the small site
are identified with scheme fiber products, with both projection equations.
A canonical isomorphism from the disjoint union of deck graphs therefore
verifies the geometric condition used by invariant-section descent.
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
namespace Ladic
variable {X : Scheme.{u}}

theorem proetale_etale_family_cover {V : X.ProEt} {I : Type*} {U : I → X.ProEt}
    (f : ∀ i, U i ⟶ V) [∀ i, Etale (f i).left]
    (hf : ∀ x : V.left, ∃ i, x ∈ Set.range (f i).left) :
    Sieve.ofArrows U f ∈ ProEt.topology X V := by
  apply Precoverage.generate_mem_toGrothendieck
  change (Presieve.ofArrows U f).map (ProEt.forget X ⋙ Over.forget X) ∈
    Scheme.proetalePrecoverage V.left
  rw [Presieve.map_ofArrows]
  apply etalePrecoverage_le_proetalePrecoverage
  exact (Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨hf, fun i => inferInstanceAs (Etale (f i).left)⟩

noncomputable def proetaleProdIsoPullback (U V : X.ProEt) :
    (U ⨯ V).left ≅ pullback U.hom V.hom :=
  (Over.forget X).mapIso (PreservesLimitPair.iso (ProEt.forget X) U V) ≪≫
    Over.prodLeftIsoPullback ((ProEt.forget X).obj U) ((ProEt.forget X).obj V)

@[reassoc (attr := simp)]
theorem proetaleProdIsoPullback_hom_fst (U V : X.ProEt) :
    (proetaleProdIsoPullback U V).hom ≫ pullback.fst _ _ =
      (prod.fst : U ⨯ V ⟶ U).left := by
  change (prodComparison (ProEt.forget X) U V).left ≫
    (Over.prodLeftIsoPullback ((ProEt.forget X).obj U) ((ProEt.forget X).obj V)).hom ≫ _ = _
  exact (congrArg (fun z => (prodComparison (ProEt.forget X) U V).left ≫ z)
    (Over.prodLeftIsoPullback_hom_fst ((ProEt.forget X).obj U) ((ProEt.forget X).obj V))).trans
    ((Over.forget X).congr_map (prodComparison_fst (ProEt.forget X) U V))

@[reassoc (attr := simp)]
theorem proetaleProdIsoPullback_hom_snd (U V : X.ProEt) :
    (proetaleProdIsoPullback U V).hom ≫ pullback.snd _ _ =
      (prod.snd : U ⨯ V ⟶ V).left := by
  change (prodComparison (ProEt.forget X) U V).left ≫
    (Over.prodLeftIsoPullback ((ProEt.forget X).obj U) ((ProEt.forget X).obj V)).hom ≫ _ = _
  exact (congrArg (fun z => (prodComparison (ProEt.forget X) U V).left ≫ z)
    (Over.prodLeftIsoPullback_hom_snd ((ProEt.forget X).obj U) ((ProEt.forget X).obj V))).trans
    ((Over.forget X).congr_map (prodComparison_snd (ProEt.forget X) U V))

theorem proetale_etale_surjective_coversTop (U : X.ProEt)
    [Etale U.hom] [Surjective U.hom] :
    (ProEt.topology X).CoversTop (fun _ : Unit => U) := by
  intro V
  haveI : Etale (prod.snd : U ⨯ V ⟶ V).left := by
    rw [← proetaleProdIsoPullback_hom_snd]
    infer_instance
  haveI : Surjective (prod.snd : U ⨯ V ⟶ V).left := by
    rw [← proetaleProdIsoPullback_hom_snd]
    infer_instance
  have hc := proetale_etale_family_cover (fun _ : Unit => (prod.snd : U ⨯ V ⟶ V))
    (fun x => ⟨(), (prod.snd : U ⨯ V ⟶ V).left.surjective x⟩)
  apply (ProEt.topology X).superset_covering _ hc
  rintro T f ⟨W, g, h, ⟨i⟩, rfl⟩
  exact ⟨(), ⟨g ≫ prod.fst⟩⟩

noncomputable def proetaleDeckMap {G : Type*} [Group G] [Finite G]
    {U : X.ProEt} (a : G →* Aut U) :
    (∐ fun _ : G => U.left) ⟶ (U ⨯ U).left :=
  Sigma.desc fun g => (prod.lift (𝟙 U) (a g).inv).left

theorem proetale_deckGraphsCover_of_isIso {G : Type*} [Group G] [Finite G]
    {U : X.ProEt} (a : G →* Aut U) [IsIso (proetaleDeckMap a)] :
    DeckGraphsCover (J := ProEt.topology X) a := by
  have hfac (g : G) : (prod.lift (𝟙 U) (a g).inv).left =
      Sigma.ι (fun _ : G => U.left) g ≫ proetaleDeckMap a := by
    simp [proetaleDeckMap]
  haveI (g : G) : Etale (prod.lift (𝟙 U) (a g).inv).left := by
    rw [hfac]
    infer_instance
  apply proetale_etale_family_cover
  intro x
  obtain ⟨y, hy⟩ := (proetaleDeckMap a).surjective x
  obtain ⟨⟨g⟩, z, hz⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (Scheme.forgetToTop ⋙ forget TopCat) (colimit.isColimit
      (Discrete.functor (fun _ : G => U.left)))) y
  refine ⟨g, z, ?_⟩
  rw [hfac, Scheme.Hom.comp_apply]
  exact (congrArg (proetaleDeckMap a) hz).trans hy

end Ladic
