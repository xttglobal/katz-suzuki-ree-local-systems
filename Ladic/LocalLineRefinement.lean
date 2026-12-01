/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.Restriction
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic

@[expose] public section

/-! # Common covers for locally trivial lines -/
open CategoryTheory Limits
universe u v w
namespace Ladic
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

theorem coversTop_product [HasBinaryProducts C]
    {I₁ I₂ : Type*} {U : I₁ → C} {V : I₂ → C}
    (hU : J.CoversTop U) (hV : J.CoversTop V) :
    J.CoversTop (fun i : I₁ × I₂ => U i.1 ⨯ V i.2) := by
  intro X
  apply J.superset_covering _ (J.intersection_covering (hU X) (hV X))
  rintro Y f ⟨⟨i, ⟨a⟩⟩, ⟨j, ⟨b⟩⟩⟩
  exact ⟨(i, j), ⟨prod.lift a b⟩⟩

noncomputable def localLineRefinementIso {R : Sheaf J RingCat.{w}}
    (M : SheafOfModules.{w} R) {U V : C} (f : V ⟶ U)
    (e : M.over U ≅ SheafOfModules.unit (R.over U)) :
    M.over V ≅ SheafOfModules.unit (R.over V) :=
  ((SheafOfModules.overFunctorMap R f).app M).symm ≪≫
    (SheafOfModules.overMap R f).mapIso e ≪≫ SheafOfModules.overMapUnitIso (R := R) f
end Ladic
