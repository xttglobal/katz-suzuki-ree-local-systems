/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleUnderlyingOperations

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable {C D : Type (max u v)} [Category.{v} C] [Category.{v} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (F : C ⥤ D) [F.IsContinuous J K] {R : Sheaf K RingCat.{max u v}}

/-- Linearity of a set-sheaf morphism can be checked after restriction when
restriction detects equality on the addition and scalar-product domains. -/
noncomputable def moduleHomOfRestrictedLinear
    {M N : SheafOfModules.{max u v} R}
    (f : (moduleUnderlyingSet R).obj M ⟶ (moduleUnderlyingSet R).obj N)
    (hadd : Function.Injective
      ((F.sheafPushforwardContinuous (Type (max u v)) J K).map :
        ((moduleUnderlyingSet R).obj M ⊗ (moduleUnderlyingSet R).obj M ⟶
          (moduleUnderlyingSet R).obj N) → _))
    (hsmul : Function.Injective
      ((F.sheafPushforwardContinuous (Type (max u v)) J K).map :
        ((sheafCompose K (forget RingCat.{max u v})).obj R ⊗
          (moduleUnderlyingSet R).obj M ⟶ (moduleUnderlyingSet R).obj N) → _))
    (ha : ∀ V (x y : M.val.obj (F.op.obj V)),
      moduleUnderlyingMapApp f (F.op.obj V) (x + y) = moduleUnderlyingMapApp f (F.op.obj V) x + moduleUnderlyingMapApp f (F.op.obj V) y)
    (hs : ∀ V (r : R.obj.obj (F.op.obj V)) (x : M.val.obj (F.op.obj V)),
      moduleUnderlyingMapApp f (F.op.obj V) (r • x) = r • moduleUnderlyingMapApp f (F.op.obj V) x) : M ⟶ N := by
  apply moduleHomOfUnderlying f
  · apply hadd
    ext V p
    exact ha V p.1 p.2
  · apply hsmul
    ext V p
    exact hs V p.1 p.2

/-- For an invertible coefficient map, recovering underlying maps and detecting
linearity on products recovers all module morphisms. -/
theorem modulePushforward_map_bijective
    {S : Sheaf J RingCat.{max u v}}
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{max u v} J K).obj R) [IsIso φ]
    (M N : SheafOfModules.{max u v} R)
    (hset : Function.Bijective
      ((F.sheafPushforwardContinuous (Type (max u v)) J K).map :
        ((moduleUnderlyingSet R).obj M ⟶ (moduleUnderlyingSet R).obj N) → _))
    (hadd : Function.Injective
      ((F.sheafPushforwardContinuous (Type (max u v)) J K).map :
        ((moduleUnderlyingSet R).obj M ⊗ (moduleUnderlyingSet R).obj M ⟶
          (moduleUnderlyingSet R).obj N) → _))
    (hsmul : Function.Injective
      ((F.sheafPushforwardContinuous (Type (max u v)) J K).map :
        ((sheafCompose K (forget RingCat.{max u v})).obj R ⊗
          (moduleUnderlyingSet R).obj M ⟶ (moduleUnderlyingSet R).obj N) → _)) :
    Function.Bijective ((SheafOfModules.pushforward.{max u v} φ).map :
      (M ⟶ N) → _) := by
  constructor
  · intro f g h
    have he : (moduleUnderlyingSet R).map f = (moduleUnderlyingSet R).map g := hset.1 (by
      ext V x
      exact congrArg (fun t => t.val.app V x) h)
    apply SheafOfModules.hom_ext
    ext V x
    exact congrArg (fun t => t.hom.app V x) he
  · intro f
    let g : (F.sheafPushforwardContinuous (Type (max u v)) J K).obj
        ((moduleUnderlyingSet R).obj M) ⟶
      (F.sheafPushforwardContinuous (Type (max u v)) J K).obj
        ((moduleUnderlyingSet R).obj N) := (moduleUnderlyingSet S).map f
    obtain ⟨t, ht⟩ := hset.2 g
    have ht' (V) (x : M.val.obj (F.op.obj V)) :
        moduleUnderlyingMapApp t (F.op.obj V) x = f.val.app V x :=
      congrArg (fun q => q.hom.app V x) ht
    have ha V (x y : M.val.obj (F.op.obj V)) :
        moduleUnderlyingMapApp t (F.op.obj V) (x + y) =
          moduleUnderlyingMapApp t (F.op.obj V) x + moduleUnderlyingMapApp t (F.op.obj V) y := by
      simp only [ht']
      exact map_add (f.val.app V).hom x y
    have hs V (r : R.obj.obj (F.op.obj V)) (x : M.val.obj (F.op.obj V)) :
        moduleUnderlyingMapApp t (F.op.obj V) (r • x) = r • moduleUnderlyingMapApp t (F.op.obj V) x := by
      let s := (inv φ).hom.app V r
      have hr : φ.hom.app V s = r := by
        exact congrArg (fun q => q.hom.app V r) (IsIso.inv_hom_id φ)
      rw [← hr]
      simp only [ht']
      exact (f.val.app V).hom.map_smul s x
    refine ⟨moduleHomOfRestrictedLinear F t hadd hsmul ha hs, ?_⟩
    apply SheafOfModules.hom_ext
    ext V x
    exact ht' V x

end Ladic
