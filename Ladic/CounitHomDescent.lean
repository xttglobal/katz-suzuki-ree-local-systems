/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleModuleUnit
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Yoneda

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- An invertible counit at the source recovers all maps from their direct images. -/
theorem map_bijective_of_counit_isIso
    {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {G : D ⥤ C}
    (A : L ⊣ G) (X Y : D) [IsIso (A.counit.app X)] :
    Function.Bijective (G.map : (X ⟶ Y) → (G.obj X ⟶ G.obj Y)) := by
  let e : (X ⟶ Y) ≃ (G.obj X ⟶ G.obj Y) :=
    (asIso (A.counit.app X)).symm.homFromEquiv.trans (A.homEquiv _ _)
  have he (f : X ⟶ Y) : e f = G.map f := by
    change A.homEquiv _ _ (A.counit.app X ≫ f) = G.map f
    rw [Adjunction.homEquiv_unit, G.map_comp, ← Category.assoc,
      A.right_triangle_components, Category.id_comp]
  exact (show (G.map : (X ⟶ Y) → _) = e from (funext he).symm) ▸ e.bijective

/-- Recovering every map out of an object proves the counit invertible. -/
theorem counit_isIso_of_map_bijective
    {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {G : D ⥤ C}
    (A : L ⊣ G) (X : D)
    (h : ∀ Y : D, Function.Bijective (G.map : (X ⟶ Y) → (G.obj X ⟶ G.obj Y))) :
    IsIso (A.counit.app X) := by
  apply isIso_of_coyoneda_map_bijective
  intro Y
  have he (f : X ⟶ Y) : (A.homEquiv _ _).symm (G.map f) = A.counit.app X ≫ f := by
    rw [Adjunction.homEquiv_counit]
    exact A.counit.naturality f
  exact (show (fun f : X ⟶ Y => A.counit.app X ≫ f) =
      (fun f => (A.homEquiv _ _).symm (G.map f)) from (funext he).symm) ▸
    ((A.homEquiv _ _).symm.bijective.comp (h Y))

/-- A finite-limit comparison invertible on two factors is invertible on their
chosen Cartesian product, including the pointwise product of set sheaves. -/
theorem natTrans_isIso_at_tensor
    {C D : Type*} [Category* C] [Category* D] [CartesianMonoidalCategory C]
    {L L' : C ⥤ D} (α : L ⟶ L') [PreservesFiniteLimits L] [PreservesFiniteLimits L']
    (X Y : C) [IsIso (α.app X)] [IsIso (α.app Y)] : IsIso (α.app (X ⊗ Y)) := by
  haveI (j : Discrete WalkingPair) : IsIso ((Functor.whiskerLeft (pair X Y) α).app j) := by
    rcases j with ⟨j⟩
    cases j
    · exact inferInstanceAs (IsIso (α.app X))
    · exact inferInstanceAs (IsIso (α.app Y))
  haveI : IsIso (Functor.whiskerLeft (pair X Y) α) := NatIso.isIso_of_isIso_app _
  exact natTrans_isIso_at_limit (pair X Y) α _ (tensorProductIsBinaryProduct X Y)

end Ladic
