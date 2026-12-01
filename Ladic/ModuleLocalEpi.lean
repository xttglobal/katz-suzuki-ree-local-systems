/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleLocalIso

@[expose] public section
open CategoryTheory Limits Opposite
universe u v w r t
namespace Ladic
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

theorem sheaf_hom_ext_of_coversTop {A : Type*} [Category* A]
    {I : Type t} {U : I → C} (hU : J.CoversTop U)
    {M N : Sheaf J A} {f g : M ⟶ N}
    (h : ∀ i, (J.overPullback A (U i)).map f = (J.overPullback A (U i)).map g) : f = g := by
  apply Sheaf.hom_ext
  ext W
  apply N.property.hom_ext (hU.cover W.unop)
  intro V
  obtain ⟨i, ⟨k⟩⟩ := V.hf
  rw [← f.hom.naturality, ← g.hom.naturality]
  congr 1
  exact congrArg (fun e => e.hom.app (op (Over.mk k))) (h i)

theorem module_hom_ext_of_coversTop {R : Sheaf J RingCat.{r}}
    {I : Type t} {U : I → C} (hU : J.CoversTop U)
    {M N : SheafOfModules.{w} R} {f g : M ⟶ N} (h : ∀ i, f.over (U i) = g.over (U i)) :
    f = g := by
  apply (SheafOfModules.toSheaf R).map_injective
  apply sheaf_hom_ext_of_coversTop hU
  intro i
  exact congrArg (fun k => (SheafOfModules.toSheaf (R.over (U i))).map k) (h i)

/-- Epimorphisms of module sheaves can be detected on a covering family. -/
theorem module_epi_of_coversTop {R : Sheaf J RingCat.{r}}
    {I : Type t} {U : I → C} (hU : J.CoversTop U)
    {M N : SheafOfModules.{w} R} (f : M ⟶ N) (hf : ∀ i, Epi (f.over (U i))) : Epi f where
  left_cancellation g h e := by
    apply module_hom_ext_of_coversTop hU
    intro i
    letI := hf i
    apply (cancel_epi (f.over (U i))).mp
    exact congrArg (fun k => k.over (U i)) e

end Ladic
