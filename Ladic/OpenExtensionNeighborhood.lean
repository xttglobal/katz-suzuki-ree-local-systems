/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleNeighborhoodRefinement
public import Ladic.ProetaleOpenExtension
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Algebra.Category.Grp.FilteredColimits

/-! # Vanishing of extension by zero on specializing neighborhoods

The covering-sieve refinement makes every local lift from the extension
presheaf zero. Empty sources are treated using the empty-cover sheaf
condition. Local surjectivity of sheafification and separatedness prove
zero sections for the sheaf extension, including open immersions. This
is the open-immersion case of Stacks Lemma 61.26.3 (tag 09AG); closed
inverse-image evaluation is a separate theorem.
-/

@[expose] public section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Ladic

/-- Abelian sheaves have zero sections on an object covered by the empty sieve. -/
theorem abelianSheaf_isZero_of_empty_cover {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {V : C} (hV : (⊥ : Sieve V) ∈ J V)
    (F : Sheaf J Ab.{u}) : IsZero (F.obj.obj (op V)) := by
  rw [IsZero.iff_id_eq_zero]
  apply F.property.hom_ext ⟨⊥, hV⟩
  intro I
  exact False.elim I.hf

theorem proetaleOpenExtensionPresheaf_isZero_of_empty {X : Scheme.{u}} (U : X.ProEt)
    (hU : IsSubterminal U) (F : Sheaf ((ProEt.topology X).over U) Ab.{u + 1})
    (W : X.ProEt) [IsEmpty W.left] :
    IsZero ((openExtensionPresheaf U hU F.obj).obj (op W)) := by
  classical
  by_cases hW : Nonempty (W ⟶ U)
  · have hbot : (⊥ : Sieve (supportedObject U W hW)) ∈
        (ProEt.topology X).over U (supportedObject U W hW) := by
      rw [GrothendieckTopology.mem_over_iff]
      simp only [OrderIso.map_bot]
      exact ProEt.bot_mem_topology W
    simpa only [openExtensionPresheaf, openExtensionObj, dif_pos hW] using
      abelianSheaf_isZero_of_empty_cover hbot F
  · simpa only [openExtensionPresheaf, openExtensionObj, dif_neg hW] using
      isZero_zero Ab.{u + 1}

/-- Extension by zero has no sections on affine objects specializing to a disjoint closed part. -/
theorem proetaleOpenExtensionSheaf_isZero_on_specializing
    {X : Scheme.{u}} (U : X.ProEt) (hU : IsSubterminal U)
    (F : Sheaf ((ProEt.topology X).over U) Ab.{u + 1})
    (V : X.ProEt) [IsAffine V.left] (Z : Set V.left) (hZ : IsClosed Z)
    (hdis : Disjoint (Set.range U.hom) (V.hom '' Z))
    (hsp : ∀ p : V.left, ∃ q ∈ Z, p ⤳ q) :
    IsZero (((openExtensionSheafFunctor.{u + 1,u,u + 1}
      U hU (ProEt.topology X)).obj F).obj.obj (op V)) := by
  let J : GrothendieckTopology X.ProEt := ProEt.topology X
  let P : X.ProEtᵒᵖ ⥤ Ab.{u + 1} := openExtensionPresheaf U hU F.obj
  let G : Sheaf J Ab.{u + 1} := (presheafToSheaf J Ab.{u + 1}).obj P
  let φ : P ⟶ G.obj := toSheafify J P
  haveI : Presheaf.IsLocallySurjective J φ := by
    dsimp [φ]
    infer_instance
  have hG : Presieve.IsSheaf J (G.obj ⋙ forget Ab.{u + 1}) :=
    (isSheaf_iff_isSheaf_of_type J _).mp
      (Presheaf.isSheaf_comp_of_isSheaf J G.obj (forget Ab.{u + 1}) G.property)
  have hzero (s : G.obj.obj (op V)) : s = 0 := by
    obtain ⟨ι, _, W, g, hg, hW⟩ := proetale_cover_has_closed_refinement V U Z hZ hdis hsp
      (Presheaf.imageSieve φ s) (Presheaf.imageSieve_mem J φ s)
    have hgi (i : ι) : G.obj.map (g i).op s = 0 := by
      have hz : IsZero (P.obj (op (W i))) := by
        rcases (hW i).2 with he | hn
        · letI := he
          exact proetaleOpenExtensionPresheaf_isZero_of_empty U hU F (W i)
        · have hn' : ¬ Nonempty (W i ⟶ U) := fun ⟨t⟩ => hn.false t
          simpa only [P, openExtensionPresheaf, openExtensionObj, dif_neg hn'] using
            isZero_zero Ab.{u + 1}
      obtain ⟨t, ht⟩ := (hW i).1
      rw [← ht, (AddCommGrpCat.subsingleton_of_isZero hz).elim t 0]
      exact (φ.app (op (W i))).hom.map_zero
    apply (hG.isSeparated (Sieve.ofArrows W g) hg).ext
    rintro T t ⟨W', k, _, ⟨i⟩, rfl⟩
    change G.obj.map (k ≫ g i).op s = G.obj.map (k ≫ g i).op 0
    simp only [op_comp, G.obj.map_comp, ConcreteCategory.comp_apply, hgi, map_zero]
  change IsZero (G.obj.obj (op V))
  letI : Subsingleton (G.obj.obj (op V)) := ⟨fun s t => (hzero s).trans (hzero t).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

theorem proetaleOpenExtension_isZero_on_specializing
    {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (F : Sheaf (ProEt.topology Y) Ab.{u + 1})
    (V : X.ProEt) [IsAffine V.left] (Z : Set V.left) (hZ : IsClosed Z)
    (hdis : Disjoint (Set.range j) (V.hom '' Z))
    (hsp : ∀ p : V.left, ∃ q ∈ Z, p ⤳ q) :
    IsZero (((proetaleOpenExtension j).obj F).obj.obj (op V)) :=
  proetaleOpenExtensionSheaf_isZero_on_specializing (ProEt.mk j) (proetaleOpen_isSubterminal j)
    ((proetaleSliceSheafEquivalence (ProEt.mk j) Ab.{u + 1}).inverse.obj F) V Z hZ hdis hsp

end Ladic
