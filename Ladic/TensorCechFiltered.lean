/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FilteredEqualizerCocones
public import Ladic.TensorSquareColimit
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Filtered.Connected

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The scalar map as a morphism of algebras. -/
def commAlgUnit (B : Type u) [CommRing B] (A : CommAlgCat.{u} B) :
    CommAlgCat.of B B ⟶ A := CommAlgCat.ofHom (Algebra.ofId B A)

theorem commAlgUnit_comp (B : Type u) [CommRing B]
    {A C : CommAlgCat.{u} B} (f : A ⟶ C) :
    commAlgUnit B A ≫ f = commAlgUnit B C :=
  CommAlgCat.hom_ext (Subsingleton.elim _ _)

/-- The descent fork uses the two tensor-factor inclusions. -/
def tensorCechFork (B : Type u) [CommRing B]
    (Q : CommAlgCat.{u} B ⥤ Type (u + 1)) (A : CommAlgCat.{u} B) :
    Fork (Q.map ((tensorSquareLeft B).app A))
      (Q.map ((tensorSquareRight B).app A)) :=
  Fork.ofι (Q.map (commAlgUnit B A)) (by
    rw [← Q.map_comp, ← Q.map_comp]
    exact congrArg Q.map ((commAlgUnit_comp B ((tensorSquareLeft B).app A)).trans
      (commAlgUnit_comp B ((tensorSquareRight B).app A)).symm))

/-- For a filtered-colimit-preserving functor, tensor Čech equalizers
pass from the stages to the colimit algebra. -/
noncomputable def tensorCechFork_isLimit_of_filtered
    (B : Type u) [CommRing B] (Q : CommAlgCat.{u} B ⥤ Type (u + 1))
    [PreservesFilteredColimitsOfSize.{u, u} Q]
    {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ CommAlgCat.{u} B} (c : Cocone F) (hc : IsColimit c)
    (h : ∀ j, IsLimit (tensorCechFork B Q (F.obj j))) :
    IsLimit (tensorCechFork B Q c.pt) := by
  let K := (Functor.const J).obj (CommAlgCat.of B B)
  let α : K ⟶ F :=
    { app := fun j => commAlgUnit B (F.obj j)
      naturality := by
        intro i j f
        change 𝟙 _ ≫ commAlgUnit B (F.obj j) = commAlgUnit B (F.obj i) ≫ F.map f
        rw [Category.id_comp, commAlgUnit_comp] }
  let β := Functor.whiskerLeft F (tensorSquareLeft B)
  let γ := Functor.whiskerLeft F (tensorSquareRight B)
  let a := Functor.whiskerRight α Q
  let b := Functor.whiskerRight β Q
  let g := Functor.whiskerRight γ Q
  have w : a ≫ b = a ≫ g := by
    apply NatTrans.ext
    funext j
    change Q.map (commAlgUnit B (F.obj j)) ≫ Q.map ((tensorSquareLeft B).app (F.obj j)) =
      Q.map (commAlgUnit B (F.obj j)) ≫ Q.map ((tensorSquareRight B).app (F.obj j))
    exact (tensorCechFork B Q (F.obj j)).condition
  haveI : IsConnected J := IsFiltered.isConnected J
  let c₀ := Q.mapCocone (constCocone J (CommAlgCat.of B B))
  let c₁ := Q.mapCocone c
  let c₂ := Q.mapCocone ((tensorSquare B).mapCocone c)
  refine filteredEqualizerCocones a b g w h c₀ c₁ c₂
    (isColimitOfPreserves Q (isColimitConstCocone J _))
    (isColimitOfPreserves Q hc)
    (isColimitOfPreserves Q (tensorSquareIsColimit B F c hc))
    _ _ _ (tensorCechFork B Q c.pt).condition ?_ ?_ ?_
  · intro j
    change Q.map (𝟙 _) ≫ Q.map (commAlgUnit B c.pt) =
      Q.map (commAlgUnit B (F.obj j)) ≫ Q.map (c.ι.app j)
    simp only [← Q.map_comp, Category.id_comp, commAlgUnit_comp]
    rfl
  · intro j
    change Q.map (c.ι.app j) ≫ Q.map ((tensorSquareLeft B).app c.pt) =
      Q.map ((tensorSquareLeft B).app (F.obj j)) ≫ Q.map ((tensorSquare B).map (c.ι.app j))
    rw [← Q.map_comp, ← Q.map_comp]
    have hh := (tensorSquareLeft B).naturality (c.ι.app j)
    change c.ι.app j ≫ (tensorSquareLeft B).app c.pt =
      (tensorSquareLeft B).app (F.obj j) ≫ (tensorSquare B).map (c.ι.app j) at hh
    exact congrArg Q.map hh
  · intro j
    change Q.map (c.ι.app j) ≫ Q.map ((tensorSquareRight B).app c.pt) =
      Q.map ((tensorSquareRight B).app (F.obj j)) ≫ Q.map ((tensorSquare B).map (c.ι.app j))
    rw [← Q.map_comp, ← Q.map_comp]
    have hh := (tensorSquareRight B).naturality (c.ι.app j)
    change c.ι.app j ≫ (tensorSquareRight B).app c.pt =
      (tensorSquareRight B).app (F.obj j) ≫ (tensorSquare B).map (c.ι.app j) at hh
    exact congrArg Q.map hh

end Ladic
