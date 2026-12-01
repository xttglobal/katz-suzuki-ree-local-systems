/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SheafCohomologyRepresentableSections
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-! Injective abelian sheaves on a topological space are flasque, using the free
abelian represented sheaf and the injective lifting property. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
variable (X : TopCat.{u})
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem topologicalFreeAbelianRepresentable_mono {U V : Opens X} (i : U ⟶ V) :
    Mono ((freeAbelianRepresentableFunctor (Opens.grothendieckTopology X)).map i) := by
  let a := Functor.whiskerRight (yoneda.map i) AddCommGrpCat.free
  have hm : ∀ W, Mono (a.app W) := by
    intro W
    change Mono (AddCommGrpCat.free.map ((yoneda.map i).app W))
    letI : Mono ((yoneda.map i).app W) :=
      (mono_iff_injective _).mpr (by
        intro a b _
        change W.unop ⟶ U at a b
        exact Subsingleton.elim a b)
    infer_instance
  letI := hm
  letI : Mono a := NatTrans.mono_of_mono_app a
  change Mono ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).map a)
  infer_instance

theorem topologicalInjective_sections_surjective
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) [Injective F]
    {U V : Opens X} (i : U ⟶ V) : Function.Surjective (F.obj.map i.op) := by
  intro b
  let g := (freeAbelianRepresentableHomAddEquiv (Opens.grothendieckTopology X) U F).symm b
  let f := (freeAbelianRepresentableFunctor (Opens.grothendieckTopology X)).map i
  letI : Mono f := topologicalFreeAbelianRepresentable_mono X i
  let h := Injective.factorThru g f
  refine ⟨freeAbelianRepresentableHomAddEquiv (Opens.grothendieckTopology X) V F h, ?_⟩
  rw [← freeAbelianRepresentableHomAddEquiv_restrict]
  change freeAbelianRepresentableHomAddEquiv (Opens.grothendieckTopology X) U F
    (f ≫ Injective.factorThru g f) = b
  rw [Injective.comp_factorThru]
  exact (freeAbelianRepresentableHomAddEquiv (Opens.grothendieckTopology X) U F).apply_symm_apply b

instance topologicalInjective_isFlasque
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) [Injective F] :
    TopCat.Sheaf.IsFlasque F where
  epi {U V} i := (AddCommGrpCat.epi_iff_surjective (F.obj.map i)).mpr
    (topologicalInjective_sections_surjective X F i.unop)

end Ladic
