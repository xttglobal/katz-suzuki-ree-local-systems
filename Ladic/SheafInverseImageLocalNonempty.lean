/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SheafLocalNonemptyDescent

/-! Left exact left adjoints transport local sections, while a classical
adjunction detects invertibility between objects recovered by its counit. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w u' v'
namespace Ladic
set_option backward.isDefEq.respectTransparency false

theorem sheaf_inverseImage_locally_nonempty
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    (L : Sheaf J (Type w) ⥤ Sheaf K (Type w))
    [L.PreservesEpimorphisms] [PreservesFiniteLimits L]
    (P : Sheaf J (Type w)) (hP : ∀ U, sheafSectionsSieve P U ∈ J U) :
    ∀ V, sheafSectionsSieve (L.obj P) V ∈ K V := by
  haveI : Epi (sheafToPUnit P) :=
    (sheaf_locally_nonempty_iff_epi_toPUnit P).mp hP
  let e := (IsTerminal.isTerminalObj L _ (Sheaf.isTerminalTerminal J
    (Types.isTerminalPUnit : IsTerminal (PUnit : Type w)))).uniqueUpToIso
      (Sheaf.isTerminalTerminal K Types.isTerminalPUnit)
  have he : sheafToPUnit (L.obj P) = L.map (sheafToPUnit P) ≫ e.hom :=
    (Sheaf.isTerminalTerminal K Types.isTerminalPUnit).hom_ext _ _
  apply (sheaf_locally_nonempty_iff_epi_toPUnit (L.obj P)).mpr
  rw [he]
  infer_instance

theorem isIso_of_map_of_counit_isIso
    {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {G : D ⥤ C} (A : L ⊣ G)
    {X Y : D} (f : X ⟶ Y)
    [IsIso (A.counit.app X)] [IsIso (A.counit.app Y)] [IsIso (G.map f)] :
    IsIso f := by
  haveI : IsIso ((G ⋙ L).map f) :=
    inferInstanceAs (IsIso (L.map (G.map f)))
  haveI : IsIso (A.counit.app X ≫ (𝟭 D).map f) := by
    rw [← A.counit.naturality f]
    infer_instance
  exact IsIso.of_isIso_comp_left (A.counit.app X) ((𝟭 D).map f)

end Ladic
