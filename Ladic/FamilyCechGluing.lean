/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FamilyCechComparison
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Sites.IsSheafFor

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u v w t
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The Čech cone is limiting exactly when compatible local sections
have a unique global section. The index type need not be finite. -/
theorem familyCechCone_isLimit_iff_unique
    {C : Type v} [Category.{u} C] [HasPushouts C] (Q : C ⥤ Type t)
    {K : Type w} {A : C} {B : K → C} (f : ∀ k, A ⟶ B k) :
    Nonempty (IsLimit (Q.mapCone (familyCechCone f))) ↔
      ∀ x : ∀ k, Q.obj (B k),
        (∀ i j, Q.map (pushout.inl (f i) (f j)) (x i) =
          Q.map (pushout.inr (f i) (f j)) (x j)) →
        ∃! y : Q.obj A, ∀ k, Q.map (f k) y = x k := by
  rw [Types.isLimit_iff]
  constructor
  · intro h x hx
    let s : ∀ j, ((familyCechIndex f).multicospan ⋙ Q).obj j
      | .left k => x k
      | .right k => Q.map (pushout.inl (f k.1) (f k.2)) (x k.1)
    have hs : s ∈ ((familyCechIndex f).multicospan ⋙ Q).sections := by
      intro i j g
      cases g with
      | id => simp [s]; rfl
      | fst k => rfl
      | snd k => exact (hx k.1 k.2).symm
    obtain ⟨y, hy, hu⟩ := h s hs
    refine ⟨y, fun k => hy (.left k), fun z hz => hu z ?_⟩
    rintro (k | k)
    · exact hz k
    · change Q.map (f k.1 ≫ pushout.inl _ _) z = _
      rw [Q.map_comp]
      exact congrArg (Q.map (pushout.inl (f k.1) (f k.2))) (hz k.1)
  · intro h s hs
    have hx (i j : K) :
        Q.map (pushout.inl (f i) (f j)) (s (.left i)) =
          Q.map (pushout.inr (f i) (f j)) (s (.left j)) :=
      (hs (WalkingMulticospan.Hom.fst (J := MulticospanShape.prod K) (i, j))).trans
        (hs (WalkingMulticospan.Hom.snd (J := MulticospanShape.prod K) (i, j))).symm
    obtain ⟨y, hy, hu⟩ := h (fun k => s (.left k)) hx
    refine ⟨y, ?_, fun z hz => hu z (fun k => hz (.left k))⟩
    rintro (k | k)
    · exact hy k
    · change Q.map (f k.1 ≫ pushout.inl _ _) y = _
      rw [Q.map_comp]
      exact (congrArg (Q.map (pushout.inl (f k.1) (f k.2))) (hy k.1)).trans
        (hs (WalkingMulticospan.Hom.fst (J := MulticospanShape.prod K) k))

/-- Descent on a finite subfamily and on each of its one-element
enlargements implies descent on the entire family. -/
noncomputable def familyCechCone_isLimit_of_finite_enlargements
    {C : Type v} [Category.{u} C] [HasPushouts C] (Q : C ⥤ Type t)
    {K : Type w} {A : C} {B : K → C} (f : ∀ k, A ⟶ B k)
    (s : Finset K)
    (h : ∀ t : Finset K, s ⊆ t →
      Nonempty (IsLimit (Q.mapCone (familyCechCone (fun k : t => f k))))) :
    IsLimit (Q.mapCone (familyCechCone f)) := by
  classical
  apply Classical.choice
  apply (familyCechCone_isLimit_iff_unique Q f).mpr
  intro x hx
  have glue (t : Finset K) (ht : s ⊆ t) :
      ∃! y : Q.obj A, ∀ k : t, Q.map (f k) y = x k :=
    (familyCechCone_isLimit_iff_unique Q (fun k : t => f k)).mp (h t ht)
      (fun k => x k) (fun i j => hx i j)
  obtain ⟨y, hy, hu⟩ := glue s (Finset.Subset.refl s)
  refine ⟨y, ?_, fun z hz => hu z (fun k => hz k)⟩
  intro k
  obtain ⟨z, hz, _⟩ := glue (insert k s) (Finset.subset_insert k s)
  have he : z = y := hu z (fun i => hz ⟨i, Finset.mem_insert_of_mem i.property⟩)
  exact he ▸ hz ⟨k, Finset.mem_insert_self k s⟩

/-- The limiting algebraic Čech cone gives the usual presieve sheaf
condition on the opposite category. -/
theorem familyCechCone_isSheafFor
    {C : Type v} [Category.{u} C] [HasPushouts C] (Q : C ⥤ Type t)
    {K : Type w} {A : C} {B : K → C} (f : ∀ k, A ⟶ B k)
    (h : IsLimit (Q.mapCone (familyCechCone f))) :
    Presieve.IsSheafFor (unopUnop C ⋙ Q)
      (Presieve.ofArrows (fun k => Opposite.op (B k)) (fun k => (f k).op)) := by
  apply (Presieve.isSheafFor_arrows_iff _ _).mpr
  intro x hx
  apply (familyCechCone_isLimit_iff_unique Q f).mp ⟨h⟩ x
  intro i j
  exact hx i j (Opposite.op (pushout (f i) (f j)))
    (pushout.inl (f i) (f j)).op (pushout.inr (f i) (f j)).op
    (congrArg Quiver.Hom.op (pushout.condition (f := f i) (g := f j)))

end Ladic
