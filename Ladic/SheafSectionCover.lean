/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Functor.EpiMono

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v u' v' w
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Local existence of sections is precisely epimorphy of the terminal map.
The reverse direction supplies a covering family, indexed by sections. -/
theorem sheaf_section_cover_iff_epi {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} [HasSheafify J (Type w)]
    (T : Sheaf J (Type w)) :
    (∃ (I : Type (max u w)) (U : I → C), J.CoversTop U ∧
      ∀ i, Nonempty (T.obj.obj (op (U i)))) ↔
    Epi ((Sheaf.isTerminalTerminal J Types.isTerminalPUnit).from T) := by
  let t := (Sheaf.isTerminalTerminal J Types.isTerminalPUnit).from T
  constructor
  · rintro ⟨I, U, hc, hs⟩
    haveI : Sheaf.IsLocallySurjective t := by
      constructor
      intro V y
      apply J.superset_covering _ (hc V)
      rintro W f ⟨i, ⟨g⟩⟩
      obtain ⟨s⟩ := hs i
      exact ⟨T.obj.map g.op s,
        (inferInstance : Subsingleton (PUnit : Type w)).elim _ _⟩
    exact (Sheaf.isLocallySurjective_iff_epi t).mp inferInstance
  · intro ht
    haveI : Epi t := ht
    haveI : Sheaf.IsLocallySurjective t :=
      (Sheaf.isLocallySurjective_iff_epi t).mpr ht
    let I := Σ V : C, T.obj.obj (op V)
    refine ⟨I, fun i => i.1, ?_, fun i => ⟨i.2⟩⟩
    intro V
    apply J.superset_covering _
      (Presheaf.imageSieve_mem J t.hom (U := op V) PUnit.unit)
    rintro W f ⟨s, hs⟩
    exact ⟨⟨W, s⟩, ⟨𝟙 W⟩⟩

/-- A faithful functor preserving terminal objects reflects local existence
of sections of sheaves. No finite-stage presentation or cover is an input. -/
theorem sheaf_section_cover_of_image {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    (F : Sheaf J (Type w) ⥤ Sheaf K (Type w)) [F.Faithful]
    [PreservesLimit (Functor.empty.{0} (Sheaf J (Type w))) F]
    (S : Sheaf J (Type w)) (T : Sheaf K (Type w)) (e : F.obj S ≅ T)
    (h : ∃ (I : Type (max u' w)) (U : I → D), K.CoversTop U ∧
      ∀ i, Nonempty (T.obj.obj (op (U i)))) :
    ∃ (I : Type (max u w)) (U : I → C), J.CoversTop U ∧
      ∀ i, Nonempty (S.obj.obj (op (U i))) := by
  let zC := Sheaf.isTerminalTerminal J (Types.isTerminalPUnit : IsTerminal (PUnit : Type w))
  let zD := Sheaf.isTerminalTerminal K (Types.isTerminalPUnit : IsTerminal (PUnit : Type w))
  let b := (zC.isTerminalObj F _).uniqueUpToIso zD
  haveI : Epi (zD.from T) := (sheaf_section_cover_iff_epi T).mp h
  have he : F.map (zC.from S) = e.hom ≫ zD.from T ≫ b.inv :=
    (zC.isTerminalObj F _).hom_ext _ _
  haveI : Epi (F.map (zC.from S)) := by
    rw [he]
    infer_instance
  exact (sheaf_section_cover_iff_epi S).mpr (F.epi_of_epi_map inferInstance)

end Ladic
