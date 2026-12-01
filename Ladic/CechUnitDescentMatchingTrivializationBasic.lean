/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Monad.Comonadicity

/-! The Beck equalizer coordinate of a comparison morphism is its original
adjoint transpose. This identity fixes the normalization of effective descent. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u₁ u₂ v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem comparisonUnit_map_comp_equalizer_ι
    {C : Type u₁} {D : Type u₂} [Category.{v} C] [Category.{v} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [∀ A : adj.toComonad.Coalgebra,
      HasEqualizer (G.map A.a) (adj.unit.app (G.obj A.A))]
    (M : C) (A : adj.toComonad.Coalgebra) (f : (Comonad.comparison adj).obj M ⟶ A) :
    ((Comonad.ComonadicityInternal.comparisonAdjunction adj).unit.app M ≫
      (Comonad.ComonadicityInternal.rightAdjointComparison adj).map f) ≫
        equalizer.ι (G.map A.a) (adj.unit.app (G.obj A.A)) =
      adj.homEquiv M A.A f.f := by
  let q := Comonad.ComonadicityInternal.comparisonAdjunction adj
  have he : q.homEquiv M A f =
      Comonad.ComonadicityInternal.comparisonRightAdjointHomEquiv adj A M f := by
    simp only [q, Comonad.ComonadicityInternal.comparisonAdjunction,
      Adjunction.adjunctionOfEquivRight, Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  calc
    _ = q.homEquiv M A f ≫ equalizer.ι (G.map A.a) (adj.unit.app (G.obj A.A)) :=
      congrArg (fun k : M ⟶ Comonad.ComonadicityInternal.comparisonRightAdjointObj adj A =>
        k ≫ equalizer.ι (G.map A.a) (adj.unit.app (G.obj A.A)))
        (q.homEquiv_unit M A f).symm
    _ = Comonad.ComonadicityInternal.comparisonRightAdjointHomEquiv adj A M f ≫
        equalizer.ι (G.map A.a) (adj.unit.app (G.obj A.A)) :=
      congrArg (fun k : M ⟶ Comonad.ComonadicityInternal.comparisonRightAdjointObj adj A =>
        k ≫ equalizer.ι (G.map A.a) (adj.unit.app (G.obj A.A))) he
    _ = _ := equalizer.lift_ι _ _

end Ladic
