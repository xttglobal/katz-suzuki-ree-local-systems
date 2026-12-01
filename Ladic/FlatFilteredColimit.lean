/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.Algebra.Category.ModuleCat.AB

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Monomorphisms on a diagram extend to a preserved colimit when colimits preserve monos. -/
theorem natTrans_mono_at_colimit
    {C D J : Type*} [Category* C] [Category* D] [Category* J]
    [HasColimitsOfShape J D] [(colim : (J ⥤ D) ⥤ D).PreservesMonomorphisms]
    (F : J ⥤ C) [HasColimit F] {L L' : C ⥤ D} (α : L ⟶ L')
    [Mono (Functor.whiskerLeft F α)] [PreservesColimit F L] [PreservesColimit F L'] :
    Mono (α.app (colimit F)) := by
  have h : colimit.post F L ≫ α.app (colimit F) =
      colim.map (Functor.whiskerLeft F α) ≫ colimit.post F L' := by
    apply colimit.hom_ext
    intro j
    simp only [colimit.ι_post_assoc, colimit.ι_map_assoc, colimit.ι_post]
    exact α.naturality (colimit.ι F j)
  have he : α.app (colimit F) = inv (colimit.post F L) ≫
      colim.map (Functor.whiskerLeft F α) ≫ colimit.post F L' := by
    apply (cancel_epi (colimit.post F L)).mp
    simpa using h
  rw [he]
  infer_instance

/-- Filtered colimits of flat modules are flat. -/
theorem flat_filtered_colimit (R : Type u) [CommRing R]
    {J : Type u} [SmallCategory J] [IsFiltered J] (F : J ⥤ ModuleCat.{u} R)
    [∀ j, Module.Flat R (F.obj j)] : Module.Flat R ↑(colimit F) := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ f hf
  let g : ModuleCat.of R N ⟶ ModuleCat.of R N' := ModuleCat.ofHom f
  haveI : Mono g := (ModuleCat.mono_iff_injective g).mpr hf
  let α := (tensoringLeft (ModuleCat R)).map g
  haveI (j : J) : Mono ((Functor.whiskerLeft F α).app j) := by
    change Mono ((tensorRight (F.obj j)).map g)
    infer_instance
  haveI : Mono (Functor.whiskerLeft F α) := NatTrans.mono_of_mono_app _
  have h := natTrans_mono_at_colimit F α
  exact (ModuleCat.mono_iff_injective (α.app (colimit F))).mp h

end Ladic
