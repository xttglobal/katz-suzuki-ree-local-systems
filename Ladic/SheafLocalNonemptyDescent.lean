/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AbelianSheafTorsor
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Types.Products

/-! Local nonemptiness is detected by the epimorphism to the terminal sheaf.
Faithful inverse image therefore descends local nonemptiness for classical
objects. This is a formal topos argument, not a new geometric descent theorem. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The unique map to the explicit singleton sheaf. -/
def sheafToPUnit {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (P : Sheaf J (Type w)) : P ⟶ Sheaf.terminal J Types.isTerminalPUnit where
  hom := {
    app _ := ↾fun _ => PUnit.unit
    naturality := by intros; rfl }

/-- A sheaf is locally inhabited precisely when its terminal map is epic. -/
theorem sheaf_locally_nonempty_iff_epi_toPUnit
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J (Type w)] (P : Sheaf J (Type w)) :
    (∀ U, sheafSectionsSieve P U ∈ J U) ↔ Epi (sheafToPUnit P) := by
  rw [← Sheaf.isLocallySurjective_iff_epi]
  constructor
  · intro h
    constructor
    intro U s
    apply J.superset_covering _ (h U)
    intro V f hf
    obtain ⟨p⟩ := hf
    refine ⟨p, ?_⟩
    change (PUnit.unit : PUnit) = s
    exact Subsingleton.elim _ _
  · intro h U
    letI := h
    apply J.superset_covering _
      (Presheaf.imageSieve_mem J (sheafToPUnit P).hom
        (U := op U) PUnit.unit)
    intro V f hf
    obtain ⟨p, _⟩ := hf
    exact ⟨p⟩

/-- Restriction preserves an epimorphism between objects recovered by the
counit, provided inverse image is faithful. -/
theorem epi_map_of_counit_isIso
    {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {G : D ⥤ C} (A : L ⊣ G) [L.Faithful]
    {X Y : D} (f : X ⟶ Y) [Epi f]
    [hX : IsIso (A.counit.app X)] [hY : IsIso (A.counit.app Y)] : Epi (G.map f) := by
  haveI : Epi ((G ⋙ L).map f ≫ A.counit.app Y) := by
    rw [A.counit.naturality f]
    change Epi (A.counit.app X ≫ f)
    infer_instance
  haveI : Epi ((G ⋙ L).map f) :=
    (epi_comp_iff_of_isIso _ (A.counit.app Y)).mp inferInstance
  exact L.epi_of_epi_map (show Epi ((G ⋙ L).map f) from inferInstance)

/-- A finite-limit-preserving inverse image has invertible counit at a
terminal object whose direct image is terminal. -/
theorem counit_isIso_of_terminal
    {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {G : D ⥤ C} (A : L ⊣ G) [PreservesFiniteLimits L]
    (T : D) (hT : IsTerminal T) (hGT : IsTerminal (G.obj T)) :
    IsIso (A.counit.app T) :=
  isIso_of_isTerminal (IsTerminal.isTerminalObj L _ hGT) hT _

end Ladic
