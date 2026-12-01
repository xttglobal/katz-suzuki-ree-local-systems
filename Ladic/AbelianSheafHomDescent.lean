/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CounitHomDescent
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.Algebra.Category.Grp.Basic

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable {C D : Type (max u v)} [Category.{v} C] [Category.{v} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The forgetful functor from abelian sheaves to set sheaves. -/
abbrev abSheafUnderlyingSet (J : GrothendieckTopology C) :=
  sheafCompose J (forget Ab.{max u v})

/-- Addition expressed as a morphism of underlying set sheaves. -/
def abSheafUnderlyingAdd (M : Sheaf K Ab.{max u v}) :
    (abSheafUnderlyingSet K).obj M ⊗ (abSheafUnderlyingSet K).obj M ⟶
      (abSheafUnderlyingSet K).obj M where
  hom := {
    app V := ↾fun (p : M.obj.obj V × M.obj.obj V) => p.1 + p.2
    naturality := by
      intro V W f
      ext p
      change M.obj.obj V × M.obj.obj V at p
      exact ((M.obj.map f).hom.map_add p.1 p.2).symm }

/-- A morphism of set sheaves preserving addition is an abelian-sheaf morphism. -/
def abSheafHomOfUnderlying {M N : Sheaf K Ab.{max u v}}
    (f : (abSheafUnderlyingSet K).obj M ⟶ (abSheafUnderlyingSet K).obj N)
    (ha : abSheafUnderlyingAdd M ≫ f = (f ⊗ₘ f) ≫ abSheafUnderlyingAdd N) : M ⟶ N where
  hom := {
    app V := AddCommGrpCat.ofHom (AddMonoidHom.mk'
      (fun x : M.obj.obj V => f.hom.app V x)
      (fun x y => congrArg (fun g => g.hom.app V (x, y)) ha))
    naturality := by
      intro V W g
      ext x
      exact congrArg (fun t => t x) (f.hom.naturality g) }

/-- Restriction recovers all abelian-sheaf maps whenever it recovers underlying
set maps and detects their addition equation on the Cartesian square. -/
theorem abSheafPushforward_map_bijective
    (F : C ⥤ D) [F.IsContinuous J K]
    (M N : Sheaf K Ab.{max u v})
    (hset : Function.Bijective
      ((F.sheafPushforwardContinuous (Type (max u v)) J K).map :
        ((abSheafUnderlyingSet K).obj M ⟶ (abSheafUnderlyingSet K).obj N) → _))
    (hadd : Function.Injective
      ((F.sheafPushforwardContinuous (Type (max u v)) J K).map :
        ((abSheafUnderlyingSet K).obj M ⊗ (abSheafUnderlyingSet K).obj M ⟶
          (abSheafUnderlyingSet K).obj N) → _)) :
    Function.Bijective ((F.sheafPushforwardContinuous Ab.{max u v} J K).map :
      (M ⟶ N) → _) := by
  constructor
  · intro f g h
    have he : (abSheafUnderlyingSet K).map f = (abSheafUnderlyingSet K).map g :=
      hset.1 (by
        ext V x
        exact congrArg (fun t => t.hom.app V x) h)
    ext V x
    exact congrArg (fun t => t.hom.app V x) he
  · intro f
    let g : (F.sheafPushforwardContinuous (Type (max u v)) J K).obj
        ((abSheafUnderlyingSet K).obj M) ⟶
      (F.sheafPushforwardContinuous (Type (max u v)) J K).obj
        ((abSheafUnderlyingSet K).obj N) := (abSheafUnderlyingSet J).map f
    obtain ⟨t, ht⟩ := hset.2 g
    have ht' (V) (x : M.obj.obj (F.op.obj V)) :
        t.hom.app (F.op.obj V) x = f.hom.app V x :=
      congrArg (fun q => q.hom.app V x) ht
    have ha : abSheafUnderlyingAdd M ≫ t = (t ⊗ₘ t) ≫ abSheafUnderlyingAdd N := by
      apply hadd
      ext V p
      change M.obj.obj (F.op.obj V) × M.obj.obj (F.op.obj V) at p
      let x : N.obj.obj (F.op.obj V) := t.hom.app (F.op.obj V) p.1
      let y : N.obj.obj (F.op.obj V) := t.hom.app (F.op.obj V) p.2
      change t.hom.app (F.op.obj V) (p.1 + p.2) = x + y
      simp only [x, y, ht']
      exact map_add (f.hom.app V).hom p.1 p.2
    refine ⟨abSheafHomOfUnderlying t ha, ?_⟩
    ext V x
    exact ht' V x

end Ladic
