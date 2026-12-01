/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TopologicalInjectiveFlasque
public import Ladic.SheafCohomologyRepresentableLift
public import Ladic.SheafCohomologyTerminalComparison

/-! Flasque abelian sheaves have vanishing Ext-defined cohomology in all
positive degrees, on every open and globally. -/
@[expose] public noncomputable section
universe u w
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : TopCat.{u})
  [HasExt.{w} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

instance topologicalFlasque_injectiveCokernel
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    [TopCat.Sheaf.IsFlasque F] : TopCat.Sheaf.IsFlasque (cokernel (Injective.ι F)) := by
  letI : TopCat.Sheaf.IsFlasque (injectiveCokernelSequence F).X₁ := ‹TopCat.Sheaf.IsFlasque F›
  letI : Injective (injectiveCokernelSequence F).X₂ := by
    change Injective (Injective.under F)
    infer_instance
  exact TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂
    (injectiveCokernelSequence_shortExact F)

theorem topologicalFlasque_HPrimeOne_subsingleton
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    [TopCat.Sheaf.IsFlasque F] (U : Opens X) : Subsingleton (F.H'.{w} 1 U) := by
  apply sheafRepresentableHOne_subsingleton_of_cokernel_surjective
  letI : TopCat.Sheaf.IsFlasque (injectiveCokernelSequence F).X₁ := ‹TopCat.Sheaf.IsFlasque F›
  have h : Epi ((cokernel.π (Injective.ι F)).hom.app (op U)) :=
    TopCat.Sheaf.IsFlasque.epi_of_shortExact (injectiveCokernelSequence_shortExact F)
  exact (AddCommGrpCat.epi_iff_surjective _).mp h

theorem topologicalFlasque_HPrime_succ_subsingleton
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    [TopCat.Sheaf.IsFlasque F] (n : ℕ) (U : Opens X) :
    Subsingleton (F.H'.{w} (n + 1) U) := by
  induction n generalizing F with
  | zero => exact topologicalFlasque_HPrimeOne_subsingleton X F U
  | succ n ih =>
    let Q := cokernel (Injective.ι F)
    letI : TopCat.Sheaf.IsFlasque Q := topologicalFlasque_injectiveCokernel X F
    letI : Subsingleton (Q.H'.{w} (n + 1) U) := ih Q
    letI : Injective (injectiveCokernelSequence F).X₂ := by
      change Injective (Injective.under F)
      infer_instance
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁
      (freeAbelianRepresentableSheaf (Opens.grothendieckTopology X) U)
      (injectiveCokernelSequence_shortExact F) x (Ext.eq_zero_of_injective _) rfl
    change Q.H'.{w} (n + 1) U at y
    have hz : y = 0 := Subsingleton.elim _ _
    rw [hz, Ext.zero_comp] at hy
    exact hy.symm

theorem topologicalFlasque_H_succ_subsingleton
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    [TopCat.Sheaf.IsFlasque F] (n : ℕ) : Subsingleton (Sheaf.H.{w,u} F (n + 1)) := by
  let hT : IsTerminal (⊤ : Opens X) :=
    IsTerminal.ofUniqueHom (fun U => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)
  letI := topologicalFlasque_HPrime_succ_subsingleton X F n ⊤
  exact (sheafCohomologyTerminalEquiv (Opens.grothendieckTopology X) hT F (n + 1)).symm.injective.subsingleton

end Ladic
