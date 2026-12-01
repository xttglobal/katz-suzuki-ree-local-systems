/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w t
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The sheaf condition gives the limiting multifork on any specified
pairwise pullback objects, retaining their maps. -/
noncomputable def sheaf_multifork_isLimit
    {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ Type w)
    {K : Type t} (D : WalkingMulticospan (MulticospanShape.prod K) ⥤ Cᵒᵖ)
    (c : Cone D)
    (hp : ∀ k : K × K, IsPullback (D.map (.fst k)).unop (D.map (.snd k)).unop
      (c.π.app (.left k.1)).unop (c.π.app (.left k.2)).unop)
    (hs : Presieve.IsSheafFor P (Presieve.ofArrows (X := c.pt.unop)
      (fun k => (D.obj (.left k)).unop) (fun k => (c.π.app (.left k)).unop))) :
    IsLimit (P.mapCone c) := by
  have glue (E : Cone (D ⋙ P)) (x : E.pt) :
      ∃! y : P.obj c.pt, ∀ k, P.map (c.π.app (.left k)) y = E.π.app (.left k) x := by
    apply (Presieve.isSheafFor_arrows_iff P _).mp hs
    intro i j Z a b w
    let l := (hp (i, j)).lift a b w
    have hh := (E.w (WalkingMulticospan.Hom.fst
      (J := MulticospanShape.prod K) (i, j))).trans
        (E.w (WalkingMulticospan.Hom.snd
          (J := MulticospanShape.prod K) (i, j))).symm
    have ha : D.map (WalkingMulticospan.Hom.fst (J := MulticospanShape.prod K) (i, j)) ≫
        l.op = a.op := congrArg Quiver.Hom.op ((hp (i, j)).lift_fst a b w)
    have hb : D.map (WalkingMulticospan.Hom.snd (J := MulticospanShape.prod K) (i, j)) ≫
        l.op = b.op := congrArg Quiver.Hom.op ((hp (i, j)).lift_snd a b w)
    have hy := congrArg (fun m => m ≫ P.map l.op) hh
    simp only [Functor.comp_map, Category.assoc, ← P.map_comp, ha, hb] at hy
    exact congrArg (fun m => m x) hy
  choose lift fac uniq using glue
  refine ⟨fun E => ↾(lift E), ?_, ?_⟩
  · intro E k
    cases k with
    | left k => exact ConcreteCategory.hom_ext _ _ (fun x => fac E x k)
    | right k =>
      change _ ≫ P.map (c.π.app (.right k)) = _
      rw [← c.w (WalkingMulticospan.Hom.fst k)]
      rw [P.map_comp, ← Category.assoc]
      have hl : (↾(lift E)) ≫ P.map (c.π.app (.left k.1)) = E.π.app (.left k.1) :=
        ConcreteCategory.hom_ext _ _ (fun x => fac E x k.1)
      change ((↾(lift E)) ≫ P.map (c.π.app (.left k.1))) ≫
        P.map (D.map (WalkingMulticospan.Hom.fst k)) = _
      rw [hl]
      exact E.w (WalkingMulticospan.Hom.fst k)
  · intro E m hm
    apply ConcreteCategory.hom_ext
    intro x
    apply uniq E x (m x)
    intro k
    exact congrArg (fun a => a x) (hm (.left k))

end Ladic
